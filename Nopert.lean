module

public import Rupert.Equivalences.CoordinatesVertices
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-- Fail the build if a proof uses any axiom beyond Lean's three standard axioms. -/
public meta def Nopert.checkAxioms (decl : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  for ax in ← Lean.collectAxioms decl do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{decl} depends on unexpected axiom {ax}"
