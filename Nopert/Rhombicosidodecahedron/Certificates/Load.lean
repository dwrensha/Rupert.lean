module
public import Nopert.Rhombicosidodecahedron.Roots
public meta import Nopert.Rhombicosidodecahedron.Roots
public import Nopert.Rhombicosidodecahedron.Separation.Tree
public meta import Nopert.Rhombicosidodecahedron.Certificates.Search
public meta import Nopert.Rhombicosidodecahedron.Certificates.Plan
public meta import Lean.Elab.Command
public meta import Lean.AddDecl

/-!
# Checking the 60-vertex cover

Workers reconstruct the supporting normals, then submit small trees to the
kernel using reflexivity. The final assembly only imports a proposition about
each piece. The plan and the reconstruction code are outside the proof.
-/

namespace Icosahedral.RID.CompleteProof
open Lean Elab Cayley.K Icosahedral.Sep Icosahedral.RID.Sep

meta section

private def parse : Nat → List String → Option (Tree × List String)
  | 0, _ | _, [] => none
  | n+1, s :: ss => do
    if s == "H" then return (.hole, ss)
    if s.startsWith "P" then return (.patch, ss)
    let i ← (s.drop 1).toString.toNat?
    if s.startsWith "D" then return (.domain i, ss)
    if s.startsWith "W" then return (.gap i default default, ss)
    guard (s.startsWith "S" && i < 5)
    let (l, ss) ← parse n ss
    let (r, ss) ← parse n ss
    return (.split i l r, ss)

private def fill (small : Bool) (b : KBox) : Tree → CoreM Tree
  | .split d l r => do
    let (x,y) := b.split d
    return .split d (← fill small x l) (← fill small y r)
  | .gap i _ _ => do
    let some t := Search.witness b small i |
      throwError "failed to reconstruct normals for vertex {i} on face {b.face} at {b.c}"
    return t
  | t => pure t

private def intE : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

private def listIntE (l : List Int) : Expr :=
  l.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Int) (intE x) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Int))

private def boxE (b : KBox) : Expr :=
  mkApp5 (mkConst ``KBox.mk) (mkRawNatLit b.chart) (mkRawNatLit b.face)
    (mkRawNatLit b.K) (listIntE b.c) (listIntE b.h)

private def normalE (a : Normal) : Expr :=
  mkApp4 (mkConst ``Normal.mk) (mkRawNatLit a.top) (intE a.a) (intE a.b) (intE a.d)

private def treeE : Tree → Expr
  | .split d l r => mkApp3 (mkConst ``Tree.split) (mkRawNatLit d) (treeE l) (treeE r)
  | .domain c => mkApp (mkConst ``Tree.domain) (mkRawNatLit c)
  | .gap i p q => mkApp3 (mkConst ``Tree.gap) (mkRawNatLit i) (normalE p) (normalE q)
  | .hole => mkConst ``Tree.hole
  | .patch => mkConst ``Tree.patch

private def leaves : Tree → Nat
  | .split _ l r => leaves l + leaves r
  | _ => 1

private def declare (name : Name) (small : Bool) (b : KBox) (proof : Expr) : CoreM Unit :=
  addDecl <| .thmDecl {
    name, levelParams := [], type := mkApp2 (mkConst ``Certified) (toExpr small) (boxE b)
    value := proof }

private def refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def combine (small : Bool) (b : KBox) (d : Nat) (l r : Expr) : Expr :=
  mkApp6 (mkConst ``Icosahedral.RID.Sep.join) (toExpr small) (boxE b) (mkRawNatLit d) refl l r

private def proveTree (name : Name) (small : Bool) (b : KBox) (t : Tree) : CoreM Expr := do
  if let .split d l r := t then
    if leaves t > 16 then
      let (x,y) := b.split d
      return combine small b d (← proveTree (name.num 0) small x l)
        (← proveTree (name.num 1) small y r)
  declare name small b (mkApp4 (mkConst ``chunk) (toExpr small) (boxE b) (treeE t) refl)
  return mkConst name

/-- Traverse in the same order during checking and final assembly. -/
private def visit (worker : Option Nat) (small : Bool) (b : KBox) (t : Tree) (i : Nat) :
    CoreM (Expr × Nat) := do
  if let .split d l r := t then
    if leaves t > (if small then 12 else 64) then
      let (x,y) := b.split d
      let (lhs,j) ← visit worker small x l i
      let (rhs,k) ← visit worker small y r j
      return (combine small b d lhs rhs, k)
  let name := `Icosahedral.RID.CompleteProof ++ Name.mkSimple s!"piece_{i}"
  if worker == some (i % 16) then
    let proof ← proveTree (mkPrivateName (← getEnv) (name.str "chunk")) small b (← fill small b t)
    withExporting <| declare name small b proof
  return (mkConst name, i+1)

private def run (worker : Option Nat) : CoreM Unit := do
  let mut i := 0
  for r in [:26] do
    let some (t,[]) := parse 128 (plan[r]!.splitOn " ") | throwError "invalid root {r}"
    let small := decide (6 ≤ r)
    let b := if small then cornerRoot ((r-6)/5) ((r-6)%5) else globalRoot r
    let (proof, next) ← visit worker small b t i
    i := next
    if worker.isNone then
      let name := `Icosahedral.RID.CompleteProof ++ Name.mkSimple s!"root_{r}"
      withExporting <| declare name small b proof

elab "rid_batch " w:num : command => Command.liftCoreM (run (some w.getNat))
elab "rid_roots" : command => Command.liftCoreM (run none)

end
end Icosahedral.RID.CompleteProof
