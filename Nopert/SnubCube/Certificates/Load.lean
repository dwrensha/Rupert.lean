module
public import Nopert.SnubCube.Global
public meta import Nopert.SnubCube.Global
public meta import Nopert.Chiral.Load
public meta import Nopert.SnubCube.Certificates.Plan
public meta import Lean.Elab.Command
public meta import Lean.AddDecl

/- Adapted from NopertTriakisTetrahedron's FDKernel/Prove.lean (Apache-2.0).
The split skeleton assigns subtrees to workers. Each worker submits the
literal checker input and a proof by reflexivity to the kernel. -/
namespace SnubCube.FD
open Chiral
open Lean Elab

meta section

open Chiral.Packed (listE boxE termE rowE term? makeRow reflTrue)

private def treeE : Tree → Expr
  | .split i l r => mkApp3 (mkConst ``Tree.split) (mkRawNatLit i) (treeE l) (treeE r)
  | .hole => mkConst ``Tree.hole
  | .dom => mkConst ``Tree.dom
  | .packed rs => mkApp (mkConst ``Tree.packed) (listE ``Chiral.Packed.Row (rs.map rowE))
  | .cert ts => mkApp (mkConst ``Tree.cert) (listE ``Chiral.Term (ts.map termE))

private def leaves : Tree → Nat
  | .split _ l r => leaves l + leaves r
  | _ => 1

private def declare (name : Name) (box proof : Expr) : CoreM Unit :=
  addDecl <| .thmDecl {
    name, levelParams := [], type := mkApp (mkConst ``Certified) box, value := proof }

private def join (b : Box) (i : Nat) (l r : Expr) : Expr :=
  mkApp5 (mkConst ``certified_split) (boxE b) (mkRawNatLit i) reflTrue l r

/-- Separate declarations let the kernel release its reduction cache between
chunks. Using literal boxes means a join only needs to compute one split. -/
private def proveTree (name : Name) (b : Box) (t : Tree) : CoreM Expr := do
  if let .split i l r := t then
    if leaves t > 16 then
      let (x,y) := b.split i
      return join b i (← proveTree (name.num 0) x l) (← proveTree (name.num 1) y r)
  let box := boxE b
  declare name box (mkApp3 (mkConst ``certified_chunk) box (treeE t) reflTrue)
  return mkConst name

private def readTree : Nat → Box → List String → Option (Tree × List String)
  | 0, _, _ | _, _, [] => none
  | n+1, b, s::ss => do
    if s == "H" then return (.hole, ss)
    if s == "D" then return (.dom, ss)
    let rest := (s.drop 1).toString
    -- C uses one rounded grid. T needs all three models to preserve exact ties.
    if s.startsWith "C" || s.startsWith "T" then
      let terms ← ((rest.splitOn ",").filter (· != "")).mapM term?
      if s.startsWith "T" then return (.cert terms, ss)
      return (.packed (terms.map (makeRow grid b)), ss)
    let i ← rest.toNat?
    let (l,ss) ← readTree n (b.split i).1 ss
    let (r,ss) ← readTree n (b.split i).2 ss
    return (.split i l r, ss)

private def walk (worker : Option Nat) (f : Nat) :
    Nat → Box → List String → List String → CoreM (Expr × List String × List String)
  | 0, _, _, _ | _, _, [], _ => throwError "bad skeleton"
  | d+1, b, s::ss, data => do
    let some i := (s.drop 1).toString.toNat? | throwError "bad node"
    if s.startsWith "S" then
      let (x,y) := b.split i
      let (l,ss,data) ← walk worker f d x ss data
      let (r,ss,data) ← walk worker f d y ss data
      return (join b i l r,ss,data)
    let name := `SnubCube.FD ++ Name.mkSimple s!"piece_{f}_{ss.length}"
    if worker == some i then
      let some (t,data) := readTree 80 b data | throwError "invalid subtree"
      let proof ← proveTree (mkPrivateName (← getEnv) (name.str "chunk")) b t
      withExporting <| declare name (boxE b) proof
      return (mkConst name,ss,data)
    return (mkConst name,ss,data)

elab "snub_batch " k:num s:str : command => Command.liftCoreM do
  let mut data := s.getString.splitOn " "
  for f in [:6] do
    let (_,_,rest) ← walk (some k.getNat) f 80 (rootBox f) (skeleton[f]!.splitOn " ") data
    data := rest
  unless data.isEmpty do throwError "unused certificate data"

elab "snub_roots" : command => Command.liftCoreM do
  for f in [:6] do
    let (proof,_,_) ← walk none f 80 (rootBox f) (skeleton[f]!.splitOn " ") []
    withExporting <| declare (`SnubCube.FD ++ Name.mkSimple s!"root_{f}")
      (mkApp (mkConst ``rootBox) (mkRawNatLit f)) proof

end
end SnubCube.FD
