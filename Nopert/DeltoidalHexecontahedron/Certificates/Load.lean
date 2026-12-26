module
public import Nopert.Icosahedral.Roots
public meta import Nopert.Icosahedral.Roots
public import Nopert.DeltoidalHexecontahedron.Transfer
public meta import Nopert.DeltoidalHexecontahedron.Transfer
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Search
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Plan
public meta import Lean.Elab.Command
public meta import Lean.AddDecl

/-!
# Checking the 62-vertex cover

Workers reconstruct the supporting normals, then submit trees to the
kernel using reflexivity. The final assembly only imports a proposition about
each piece. The plan and the reconstruction code are outside the proof.
-/

namespace Icosahedral.DH.CompleteProof
open Lean Elab Cayley.K
open Icosahedral.Sep (Normal)

meta section

private def parse : Nat → List String → Option (ProofTree × List String)
  | 0, _ | _, [] => none
  | n+1, s :: ss => do
    let i ← (s.drop 1).toString.toNat?
    if s.startsWith "P" then return (.localCase i, ss)
    if s.startsWith "D" then return (.domain i, ss)
    if s.startsWith "W" then return (.gap i default default, ss)
    guard (s.startsWith "S" && i < 5)
    let (l, ss) ← parse n ss
    let (r, ss) ← parse n ss
    return (.split i l r, ss)

private def fill (b : KBox) : ProofTree → CoreM ProofTree
  | .split d l r => do
    let (x,y) := b.split d
    return .split d (← fill x l) (← fill y r)
  | .gap i _ _ => do
    let some t := Search.witness b i |
      throwError "failed to reconstruct normals for vertex {i} on face {b.face} at {b.c}"
    return .gap i t.1 t.2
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
  mkApp4 (mkConst ``Icosahedral.Sep.Normal.mk) (mkRawNatLit a.top) (intE a.a) (intE a.b) (intE a.d)

private def treeE : ProofTree → Expr
  | .split d l r => mkApp3 (mkConst ``ProofTree.split) (mkRawNatLit d) (treeE l) (treeE r)
  | .domain c => mkApp (mkConst ``ProofTree.domain) (mkRawNatLit c)
  | .gap i p q => mkApp3 (mkConst ``ProofTree.gap) (mkRawNatLit i) (normalE p) (normalE q)
  | .localCase c => mkApp (mkConst ``ProofTree.localCase) (mkRawNatLit c)

private def leaves : ProofTree → Nat
  | .split _ l r => leaves l + leaves r
  | _ => 1

private def declare (name : Name) (b : KBox) (proof : Expr) : CoreM Unit :=
  addDecl <| .thmDecl {
    name, levelParams := [], type := mkApp (mkConst ``Certified) (boxE b)
    value := proof }

private def refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def combine (b : KBox) (d : Nat) (l r : Expr) : Expr :=
  mkApp5 (mkConst ``Icosahedral.DH.join) (boxE b) (mkRawNatLit d) refl l r

private def proveTree (name : Name) (b : KBox) (t : ProofTree) : CoreM Expr := do
  if let .split d l r := t then
    if leaves t > 16 then
      let (x,y) := b.split d
      return combine b d (← proveTree (name.num 0) x l)
        (← proveTree (name.num 1) y r)
  declare name b (mkApp3 (mkConst ``chunk) (boxE b) (treeE t) refl)
  return mkConst name

/-- Traverse in the same order during checking and final assembly. -/
private def visit (worker : Option Nat) (b : KBox) (t : ProofTree) (i : Nat) :
    CoreM (Expr × Nat) := do
  if let .split d l r := t then
    if leaves t > 64 then
      let (x,y) := b.split d
      let (lhs,j) ← visit worker x l i
      let (rhs,k) ← visit worker y r j
      return (combine b d lhs rhs, k)
  let name := `Icosahedral.DH.CompleteProof ++ Name.mkSimple s!"piece_{i}"
  if worker == some (i % 16) then
    let proof ← proveTree (mkPrivateName (← getEnv) (name.str "chunk")) b (← fill b t)
    withExporting <| declare name b proof
  return (mkConst name, i+1)

private def run (worker : Option Nat) : CoreM Unit := do
  let mut i := 0
  for r in [:6] do
    let some (t,[]) := parse 128 (plan[r]!.splitOn " ") | throwError "invalid root {r}"
    let b := globalRoot r
    let (proof, next) ← visit worker b t i
    i := next
    if worker.isNone then
      let name := `Icosahedral.DH.CompleteProof ++ Name.mkSimple s!"root_{r}"
      withExporting <| declare name b proof

elab "deltoidal_batch " w:num : command => Command.liftCoreM (run (some w.getNat))
elab "deltoidal_roots" : command => Command.liftCoreM (run none)

end
end Icosahedral.DH.CompleteProof
