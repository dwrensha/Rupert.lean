module
public import Rupert.Vertices

@[expose] public section
namespace Chiral
noncomputable section

def vec (v : ℝ × ℝ × ℝ) : ℝ³ := !₂[v.1,v.2.1,v.2.2]

/-- Support functional in direction (u,v) for a view along (1,p,q). -/
def score (p q u v : ℝ) (X : ℝ³) : ℝ :=
  (-u*p-v*q)*X 0 + u*X 1 + v*X 2

end
end Chiral
end
