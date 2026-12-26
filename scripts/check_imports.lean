import RupertAll
import Lean

/- Run with `lake env lean scripts/check_imports.lean` after `lake build RupertAll`.
   Inspect Lean's import graph, including private and meta imports. -/
open Lean

-- The umbrella exports each proof. Only the polar dual needs another
-- solid's geometry. In particular, Nopert may import no solid modules.
private def allowed (m dep : Name) : Bool :=
  match dep.getRoot with
  | `Nopert | `NopertsRoundup => m.getRoot != `Rupert
  | `Rhombicosidodecahedron | `DeltoidalHexecontahedron | `SnubCube
  | `SnubDodecahedron | `PentagonalHexecontahedron =>
    m.getRoot == dep.getRoot ||
    (m == `NopertsRoundup && dep == dep.getRoot) ||
    (m == `PentagonalHexecontahedron.Geometry && dep == `SnubDodecahedron.Geometry)
  | _ => true

run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames, data in env.header.moduleData do
    for dep in data.imports do
      unless allowed m dep.module do
        throwError "{m} imports {dep.module} outside the {dep.module.getRoot} proof"
