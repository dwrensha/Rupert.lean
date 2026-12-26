module

public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # Vertex lists from coordinate symmetries

The order within each orbit determines the indices in the triangle certificates.
Cyclic permutations preserve the order of the signs within each block.
-/

namespace VertexOrbits

scoped infixr:65 " ++ᵥ " => Fin.append

variable {R : Type} [Zero R] [Neg R]

/-- List the triples, then rotate the coordinates in each triple once and twice. -/
def cyclic {n : ℕ} (v : Fin n → Fin 3 → R) : Fin (n + (n + n)) → Fin 3 → R :=
  v ++ᵥ (fun i ↦ ![v i 1, v i 2, v i 0]) ++ᵥ (fun i ↦ ![v i 2, v i 0, v i 1])

def axes (x : R) : Fin 6 → Fin 3 → R :=
  cyclic ![![x, 0, 0], ![-x, 0, 0]]

def planes (x y : R) : Fin 12 → Fin 3 → R :=
  cyclic ![![0, x, y], ![0, x, -y], ![0, -x, y], ![0, -x, -y]]

def signs (x y z : R) : Fin 8 → Fin 3 → R :=
  ![![x, y, z], ![x, y, -z], ![x, -y, z], ![x, -y, -z],
    ![-x, y, z], ![-x, y, -z], ![-x, -y, z], ![-x, -y, -z]]

def corners (x : R) : Fin 8 → Fin 3 → R :=
  signs x x x

/-- All sign choices and cyclic permutations of a triple. -/
def orbit (x y z : R) : Fin 24 → Fin 3 → R :=
  cyclic (signs x y z)

end VertexOrbits
