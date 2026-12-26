"""Independent check of the three pole formulas in docs/chiral-icosahedral.md.

This check uses exact polynomial arithmetic and the project's rotation table.
It is separate from Lean's proof about the explicit vertex sets.
"""

from collections import Counter
from itertools import combinations
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


class Poly(tuple):
    """Coefficients in increasing powers of ξ, reduced using φ = ξ³ + 2ξ² - 1."""

    def __new__(cls, *coeffs):
        if len(coeffs) == 1 and isinstance(coeffs[0], cls):
            return coeffs[0]
        return tuple.__new__(cls, coeffs + (0,) * (6 - len(coeffs)))

    def __neg__(self):
        return Poly(*(-a for a in self))

    def __add__(self, other):
        return Poly(*(a + b for a, b in zip(self, Poly(other))))

    __radd__ = __add__

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        coeffs = [0] * 11
        for i, a in enumerate(self):
            for j, b in enumerate(Poly(other)):
                coeffs[i + j] += a * b
        # Substitute ξ⁶ = -1 + 6ξ² + 3ξ³ - 4ξ⁴ - 4ξ⁵ from φ² = φ + 1.
        for i in reversed(range(5)):
            for j, k in enumerate([-1, 0, 6, 3, -4, -4]):
                coeffs[i + j] += k * coeffs[i + 6]
        return Poly(*coeffs[:6])

    __rmul__ = __mul__

    def sign(self):
        if not any(self):
            return 0
        # Use the positive interval certified by SnubDodecahedron.xi_has.
        lo = 943151259243881817126719892570

        def bound(upper):
            return sum(c * (lo + int((c > 0) == upper))**i * 10**(30 * (5 - i))
                       for i, c in enumerate(self))

        if bound(False) > 0:
            return 1
        if bound(True) < 0:
            return -1
        raise ValueError("root interval too wide to determine sign")


def check():
    xi = Poly(0, 1)
    phi = xi * xi * xi + 2 * xi * xi - 1
    assert not any(phi * phi - phi - 1)

    data = (ROOT / "Nopert/Icosahedral/RotationData.lean").read_text()
    table = data.split("def groupData")[1].split("def gZ")[0]
    entries = [int(a) + int(b) * (2 * phi - 1)
               for a, b in re.findall(r"⟨(-?\d+), (-?\d+)⟩", table)]
    assert len(entries) == 60 * 9

    def rotate4(i, p):
        # Each matrix has a common denominator of four.
        return [sum(entries[9*i + 3*j + k] * p[k] for k in range(3)) for j in range(3)]

    p = [phi*phi*(1-xi), -phi*phi*phi + phi*xi + 2*phi*xi*xi, xi]
    vertices = [rotate4(i, p) for i in range(60)]
    q = vertices[23]
    d = q[0]*p[1] - q[1]*p[0]
    # Store the numerator vector and positive denominator of each pole.
    poles = [
        ([p[1]*(4*xi-q[2]), -p[0]*(4*xi-q[2]), d], xi*d),
        ([2-phi, 0, 1], Poly(1)),
        ([0, 1, phi], p[1]+phi*xi),
    ]
    faces = set()
    for (pole, den), size in zip(poles, [60, 20, 12]):
        assert den.sign() == 1
        orbit = set()
        for i in range(60):
            normal = rotate4(i, pole)
            # Both vectors in the dot product carry a factor of four.
            gaps = [(16*den - sum(a*b for a, b in zip(normal, v))).sign() for v in vertices]
            assert min(gaps) == 0
            face = tuple(j for j, g in enumerate(gaps) if g == 0)
            orbit.add(face)
            if i == 0:
                print(f"Face {face} has orbit size {size}")
        assert len(orbit) == size
        faces.update(orbit)
    assert Counter(map(len, faces)) == {3: 80, 5: 12}

    def squared(i, j):
        return sum((a-b)*(a-b) for a, b in zip(vertices[i], vertices[j]))

    edge = squared(0, 23)
    assert edge.sign() == 1
    edges = Counter()
    for face in faces:
        sides = [(i, j) for i, j in combinations(face, 2) if not any(squared(i, j) - edge)]
        assert len(sides) == len(face)
        assert set(Counter(v for pair in sides for v in pair).values()) == {2}
        edges.update(sides)
    assert len(edges) == 150 and set(edges.values()) == {2}
    for i, j in combinations(range(60), 2):
        assert (squared(i, j) - edge).sign() == int((i, j) not in edges)
    print("All 150 edges have equal length and meet exactly two supporting faces.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check()
