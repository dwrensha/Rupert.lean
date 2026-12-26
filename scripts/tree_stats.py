"""Reproduce the README tree counts from the Lean certificate plans."""

from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "Nopert"


def strings(path):
    return re.findall(r'"([^"]*)"', (ROOT / path).read_text(encoding="utf-8"))


def count(trees, batches=None):
    """Read preorder trees, expanding worker references at the current depth."""
    leaves = Counter()
    max_depth = 0

    def visit(tokens, depth):
        nonlocal max_depth
        token = next(tokens)
        if token.startswith("S"):
            visit(tokens, depth + 1)
            visit(tokens, depth + 1)
        elif batches and token.startswith("W"):
            # For RID and deltoidal there are no batches and W denotes a leaf.
            visit(batches[int(token[1:])], depth)
        else:
            max_depth = max(max_depth, depth)
            leaves[token[0]] += 1

    for tree in trees:
        tokens = iter(tree)
        visit(tokens, 0)
        if next(tokens, None) is not None:
            raise ValueError("trailing tokens in tree")
    if batches and any(next(b, None) is not None for b in batches.values()):
        raise ValueError("trailing tokens in batch")
    return sum(leaves.values()), max_depth, leaves


def chart_leaves(plans):
    # Each digit splits a box. A '+' and two indices encode a single leaf.
    trees = [
        ["S" if c.isdigit() else c for c in re.sub(r"\+..", "+", s)]
        for s in plans
    ]
    return count(trees)[0]


def report(name, folder, charts=(), blocks=0):
    folder = ROOT / folder / "Certificates"
    roots = strings(folder / "Plan.lean")
    local_plans = [s for path in charts for s in strings(path)]
    trees = [s.split() for s in roots]
    batches = {}
    # Count the stored strings before tokenizing or expanding worker references.
    tree_bytes = sum(len(s.encode("utf-8")) for s in roots + local_plans)
    for path in folder.glob("Batch*.lean"):
        plans = strings(path)
        if plans:
            plan, = plans
            tree_bytes += len(plan.encode("utf-8"))
            batches[int(path.stem[5:])] = iter(plan.split())
    if len(trees) < 6:
        raise ValueError("missing global trees")
    local = chart_leaves(local_plans) + blocks
    if len(trees) > 6:
        local += count(trees[6:])[0]  # RID corner charts
    leaves, depth, kinds = count(trees[:6], batches)
    nodes = 2 * leaves - 6
    print(f"{name:28} {nodes:7,} {leaves:7,} {depth:5} {local:6,} {tree_bytes:10,}  {dict(kinds)}")


if __name__ == "__main__":
    print(f"{'Solid':28}   Nodes  Leaves Depth  Local Tree bytes  Global leaf types")
    report("Rhombicosidodecahedron", "Rhombicosidodecahedron",
           charts=["Rhombicosidodecahedron/Certificates/ContactPlan.lean"])
    report("Deltoidal hexecontahedron", "DeltoidalHexecontahedron",
           charts=(ROOT / "DeltoidalHexecontahedron/Certificates").glob("Chart*.lean"))
    blocks = (ROOT / "SnubCube/Certificates/Blocks.lean").read_text()
    report("Snub cube", "SnubCube", blocks=len(re.findall(r"^def block\d+ :", blocks, re.M)))
    report("Snub dodecahedron", "SnubDodecahedron")
    report("Pentagonal hexecontahedron", "PentagonalHexecontahedron")
