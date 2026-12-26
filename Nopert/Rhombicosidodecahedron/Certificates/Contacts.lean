module
public import Nopert.Rhombicosidodecahedron.Certificates.Diagonal
public import Nopert.Rhombicosidodecahedron.Certificates.Lower
public import Nopert.Rhombicosidodecahedron.Certificates.Upper
public import Nopert.Rhombicosidodecahedron.Certificates.Decode
public meta import Nopert.Rhombicosidodecahedron.Certificates.Decode
public meta import Nopert.Rhombicosidodecahedron.Certificates.ContactPlan
public meta import Lean.Elab.Command
public meta import Lean.AddDecl

/-!
# Parallel checking of the RID contact charts

Each worker checks small subtrees of the local plans by reflexivity.
The kernel also checks the precomputed coefficients and the boxes at
every join, so the decoder and the scheduling code are outside the proof.
-/

namespace Icosahedral.RID
open Icosahedral.Contact

set_option maxHeartbeats 0
set_option maxRecDepth 100000

@[expose] public def table : Chart → List (Test I)
  | .diagonal => diagonalTable
  | .lower => lowerTable
  | .upper => upperTable

private theorem table_eq (m : Chart) : table m = tests m := by
  cases m
  · exact diagonalTable_eq
  · exact lowerTable_eq
  · exact upperTable_eq

public theorem contact_chunk (m : Chart) (p : Box) (t : Tree)
    (h : check (table m) m p t = true) : Certified m p :=
  ⟨t, by rw [← table_eq]; exact h⟩

public theorem contact_join (m : Chart) (p : Box) (i : Nat)
    (l : Certified m (split p i false)) (r : Certified m (split p i true)) : Certified m p := by
  obtain ⟨l, hl⟩ := l
  obtain ⟨r, hr⟩ := r
  exact ⟨.split i l r, by simp [check, hl, hr]⟩

public theorem complete_cons (m : Chart) (z : Nat × Bool × Int × String)
    (zs : List (Nat × Bool × Int × String))
    (h : Certified m (root z.1 z.2.1 z.2.2.1))
    (t : ∀ a ∈ zs, Certified m (root a.1 a.2.1 a.2.2.1)) :
    ∀ a ∈ z :: zs, Certified m (root a.1 a.2.1 a.2.2.1) :=
  List.forall_mem_cons.mpr ⟨h, t⟩

public theorem complete_nil (m : Chart) :
    ∀ a ∈ ([] : List (Nat × Bool × Int × String)), Certified m (root a.1 a.2.1 a.2.2.1) := by
  simp

open Lean Elab
meta section

private def leaves : Tree → Nat
  | .split _ l r => leaves l + leaves r
  | _ => 1

private def declare (name : Name) (type proof : Expr) : CoreM Unit :=
  withExporting <| addDecl <| .thmDecl { name, levelParams := [], type, value := proof }

private def refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Visit the same subtrees in the workers and during assembly. -/
private def visit (worker : Option Nat) (m : Expr) (p : Box) (t : Tree) (i : Nat) :
    CoreM (Expr × Nat) := do
  if let .split d l r := t then
    if leaves t > 16 then
      let (lhs, j) ← visit worker m (split p d false) l i
      let (rhs, k) ← visit worker m (split p d true) r j
      return (mkApp5 (mkConst ``contact_join) m (toExpr p) (mkRawNatLit d) lhs rhs, k)
  let name := `Icosahedral.RID ++ Name.mkSimple s!"contact_{i}"
  if worker == some (i % 16) then
    declare name (mkApp2 (mkConst ``Certified) m (toExpr p))
      (mkApp4 (mkConst ``contact_chunk) m (toExpr p) (toExpr t) refl)
  return (mkConst name, i+1)

private def run (worker : Option Nat) : CoreM Unit := do
  let mut i := 0
  for (chart, tag, name) in [(Chart.diagonal, ``Chart.diagonal, `diagonal_checked),
      (.lower, ``Chart.lower, `lower_checked), (.upper, ``Chart.upper, `upper_checked)] do
    let m := mkConst tag
    let mut proofs := []
    for z in plans chart do
      let (a, pos, j, s) := z
      let some (t, []) := decode 100 s.toList | throwError "invalid contact plan for {tag}"
      let (proof, next) ← visit worker m (root a pos j) t i
      i := next
      if worker.isNone then proofs := (z, proof) :: proofs
    if worker.isNone then
      let mut zs := []
      let mut proof := mkApp (mkConst ``complete_nil) m
      for (z, h) in proofs do
        proof := mkApp5 (mkConst ``complete_cons) m (toExpr z) (toExpr zs) h proof
        zs := z :: zs
      declare (`Icosahedral.RID ++ name) (mkApp (mkConst ``Complete) m) proof

elab "rid_contacts " w:num : command => Command.liftCoreM (run (some w.getNat))
elab "rid_contact_roots" : command => Command.liftCoreM (run none)

end
end Icosahedral.RID
