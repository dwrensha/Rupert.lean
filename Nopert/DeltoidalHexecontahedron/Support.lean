module
public import Nopert.DeltoidalHexecontahedron.SupportData
public import Nopert.Cayley.Soundness.Reduction
@[expose] public section
namespace Icosahedral.DH.Support
open scoped Matrix

/-- Every difference from the base vertex is a nonnegative combination of
up to five local directions. Denominators are retained to keep data integral. -/
theorem cone_real (a : Fin 3) (j : Fin 62) :
    (denominator a j : ℝ) • (vertex (base a) - vertex j) =
      ∑ k : Fin 5, Golden.valHom (coefficient a j k) •
        (vertex (base a) - vertex (baseNeighbor a k)) := by
  ext i
  have he := congrArg Golden.valHom (cone_identity a j i)
  simp only [map_mul, map_sub, map_sum, map_intCast] at he
  simp only [vertex, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_sum,
    Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
  simp only [div_sub_div_same, ← mul_div_assoc]
  simpa only [Finset.sum_div] using congrArg (fun x : ℝ => x/132) he

theorem base_maximum (a : Fin 3) (f : ℝ³ →ₗ[ℝ] ℝ)
    (h : ∀ k : Fin 5, f (vertex (baseNeighbor a k)) ≤ f (vertex (base a))) :
    ∀ j : Fin 62, f (vertex j) ≤ f (vertex (base a)) := by
  intro j
  have he := congrArg f (cone_real a j)
  simp only [map_smul, map_sub, map_sum, smul_eq_mul] at he
  have hp : (0:ℝ) < denominator a j := by exact_mod_cast denominator_pos a j
  have hn : 0 ≤ ∑ k : Fin 5, Golden.valHom (coefficient a j k) *
      (f (vertex (base a)) - f (vertex (baseNeighbor a k))) := by
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg
    · exact (Golden.nonneg_iff _).mp (coefficient_nonneg a j k)
    · exact sub_nonneg.mpr (h k)
  rw [← he] at hn
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hp).mp hn)

/-- Five local inequalities suffice to certify a global support maximum. -/
theorem local_maximum (f : ℝ³ →ₗ[ℝ] ℝ) (s : Fin 62)
    (h : ∀ k : Fin 5, f (vertex (adjacent s k)) ≤ f (vertex s)) :
    ∀ j : Fin 62, f (vertex j) ≤ f (vertex s) := by
  let g := frame s
  let F := f.comp (rot g).toEuclideanLin
  have hb : ∀ k : Fin 5, F (vertex (baseNeighbor (orbit s) k)) ≤ F (vertex (base (orbit s))) := by
    intro k
    simpa only [F, LinearMap.comp_apply, g, rot_vertex, frame_base, frame_neighbor] using h k
  intro j
  have hh := base_maximum (orbit s) F hb (actionIndex (inverseIndex g) j)
  have he : (rot g).toEuclideanLin (vertex (actionIndex (inverseIndex g) j)) = vertex j := by
    rw [← rot_vertex (inverseIndex g) j]
    have hm : rot g * rot (inverseIndex g) = 1 := by
      rw [rot_inverse]
      exact Cayley.SO3_mul_transpose (rot_mem_SO3 g)
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hm, Matrix.one_mulVec,
      WithLp.toLp_ofLp]
  simpa only [F, LinearMap.comp_apply, he, g, rot_vertex, frame_base] using hh

end Icosahedral.DH.Support
end
