module
public import Nopert.Rhombicosidodecahedron.SupportData
public import Nopert.Cayley.Soundness.Reduction

@[expose] public section
namespace Icosahedral.RID.Support
open scoped Matrix

/-- Every difference from the base vertex is a nonnegative combination of
four local directions. Denominators are retained to keep data integral. -/
theorem cone_real (j : Fin 60) :
    (denominator j : ℝ) • (vertex 0 - vertex j) =
      ∑ k : Fin 4, Golden.valHom (coefficient j k) •
        (vertex 0 - vertex (baseNeighbor k)) := by
  ext i
  have he := congrArg Golden.valHom (cone_identity j i)
  simp only [map_mul, map_sub, map_sum, map_intCast] at he
  simp only [vertex, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_sum,
    Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
  simp only [div_sub_div_same, ← mul_div_assoc]
  simpa only [Finset.sum_div] using congrArg (fun x : ℝ => x/80) he

theorem base_maximum (f : ℝ³ →ₗ[ℝ] ℝ)
    (h : ∀ k : Fin 4, f (vertex (baseNeighbor k)) ≤ f (vertex 0)) :
    ∀ j : Fin 60, f (vertex j) ≤ f (vertex 0) := by
  intro j
  have he := congrArg f (cone_real j)
  simp only [map_smul, map_sub, map_sum, smul_eq_mul] at he
  have hp : (0:ℝ) < denominator j := by exact_mod_cast denominator_pos j
  have hn : 0 ≤ ∑ k : Fin 4, Golden.valHom (coefficient j k) *
      (f (vertex 0) - f (vertex (baseNeighbor k))) := by
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg
    · exact (Golden.nonneg_iff _).mp (coefficient_nonneg j k)
    · exact sub_nonneg.mpr (h k)
  rw [← he] at hn
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hp).mp hn)

/-- Four local inequalities suffice to certify a global support maximum. -/
theorem local_maximum (f : ℝ³ →ₗ[ℝ] ℝ) (s : Fin 60)
    (h : ∀ k : Fin 4, f (vertex (adjacent s k)) ≤ f (vertex s)) :
    ∀ j : Fin 60, f (vertex j) ≤ f (vertex s) := by
  let g := frame s
  let F := f.comp (rot g).toEuclideanLin
  have hb : ∀ k : Fin 4, F (vertex (baseNeighbor k)) ≤ F (vertex 0) := by
    intro k
    simpa only [F, LinearMap.comp_apply, g, rot_vertex, frame_zero, frame_neighbor] using h k
  intro j
  have hh := base_maximum F hb (actionIndex (inverseIndex g) j)
  have he : (rot g).toEuclideanLin (vertex (actionIndex (inverseIndex g) j)) = vertex j := by
    rw [← rot_vertex (inverseIndex g) j]
    have hm : rot g * rot (inverseIndex g) = 1 := by
      rw [rot_inverse]
      exact Cayley.SO3_mul_transpose (rot_mem_SO3 g)
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hm, Matrix.one_mulVec,
      WithLp.toLp_ofLp]
  simpa only [F, LinearMap.comp_apply, he, g, rot_vertex, frame_zero] using hh

/-- If every edge leaving a nonempty region points downhill, a maximum over
that region is a maximum over the whole polyhedron. -/
theorem region_bound (f : ℝ³ →ₗ[ℝ] ℝ) (A : Finset (Fin 60)) (hA : A.Nonempty)
    (hboundary : ∀ a ∈ A, ∀ k : Fin 4, adjacent a k ∉ A →
      f (vertex (adjacent a k)) ≤ f (vertex a))
    (c : ℝ) (hc : ∀ a ∈ A, f (vertex a) ≤ c) :
    ∀ j : Fin 60, f (vertex j) ≤ c := by
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image A (fun a => f (vertex a)) hA
  have hlocal : ∀ k : Fin 4, f (vertex (adjacent a k)) ≤ f (vertex a) := by
    intro k
    by_cases hk : adjacent a k ∈ A
    · exact hm _ hk
    · exact hboundary a ha k hk
  exact fun j => (local_maximum f a hlocal j).trans (hc a ha)

end Icosahedral.RID.Support
end
