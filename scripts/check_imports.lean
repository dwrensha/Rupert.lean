import RupertAll
import Lean

/- Run with `lake env lean scripts/check_imports.lean` after `lake build RupertAll`.
   Inspect Lean's import graph, including private and meta imports. -/
open Lean

private def solids : List Name :=
  [`Nopert.DeltoidalHexecontahedron, `Nopert.PentagonalHexecontahedron,
   `Nopert.Rhombicosidodecahedron, `Nopert.SnubCube, `Nopert.SnubDodecahedron]

-- Keep the fast build independent of Nopert and shared code independent of
-- each solid. Only the polar dual needs another solid's geometry.
private def allowed (m dep : Name) : Bool := Id.run do
  if dep.getRoot != `Nopert then return true
  if m.getRoot == `Rupert then return false
  if dep == `Nopert then return m == `RupertAll
  let some solid := solids.find? (·.isPrefixOf dep) | return true
  return solid.isPrefixOf m ||
    (m == `Nopert && dep == solid) ||
    (m == `Nopert.PentagonalHexecontahedron.Geometry && dep == `Nopert.SnubDodecahedron.Geometry)

run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames, data in env.header.moduleData do
    for dep in data.imports do
      unless allowed m dep.module do
        throwError "Unexpected import of {dep.module} by {m}"
