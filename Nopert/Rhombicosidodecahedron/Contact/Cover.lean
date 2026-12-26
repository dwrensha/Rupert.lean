module
public import Nopert.Rhombicosidodecahedron.Contact.Patches

@[expose] public section
namespace Icosahedral.RID
open Icosahedral.Contact
open Cayley
noncomputable section

private def axisNo (i : Fin 7) := if i.val = 6 then 1 else 3+i.val/2
private def side (i : Fin 7) := decide (i.val%2 = 0)
private def axis2 (m : Chart) (j : Fin 4) : Int :=
  if j.val = 0 then -3 else if m = .diagonal then
    (if j.val = 1 then 2 else if j.val = 2 then -2 else 1)
  else if j.val = 1 then 0 else -1

private def labels (m : Chart) :=
  (plans m).map fun e => (e.1,e.2.1,e.2.2.1)

private theorem present (m : Chart) :
    ∀ (i : Fin 7) (j : Fin 4), (i.val < 6 ∨ m ≠ .diagonal) →
    (j.val < 3 ∨ m = .diagonal) → (axisNo i,side i,axis2 m j) ∈ labels m := by
  cases m <;> decide +kernel

private theorem boxes {m : Chart} {v : Params ℝ} (ok : Complete m) (hv : Full v)
    (face : Face m v) : ∃ p, Certified m p ∧ InBox p v := by
  obtain ⟨s,a,b,x,y,z⟩ := hv
  let f : I := ⟨-unit,unit⟩
  let l : I := ⟨0,unit⟩
  have hf (q : ℝ) (hq : |q| ≤ 1) : f.Has q := by
    rcases abs_le.mp hq with ⟨lo,hi⟩
    simp only [I.Has,f,Int.cast_neg]
    simpa using And.intro (mul_le_mul_of_nonneg_right lo posUnit.le)
      (mul_le_mul_of_nonneg_right hi posUnit.le)
  have hl (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) : l.Has q := by
    simp only [I.Has,l,Int.cast_zero]
    simpa using And.intro (mul_le_mul_of_nonneg_right hq.1 posUnit.le)
      (mul_le_mul_of_nonneg_right hq.2 posUnit.le)
  have hp (q : ℝ) (hq : q = 1) : (pt 1).Has q := by simpa [hq] using point 1
  have hn (q : ℝ) (hq : q = -1) : (pt (-1)).Has q := by simpa [hq] using point (-1)
  have i : ∃ i : Fin 7, (i.val < 6 ∨ m ≠ .diagonal) ∧
      ∀ p : Box, InBox p v → InBox (p.set (axisNo i) (pt (if side i then 1 else -1))) v := by
    rcases face.1 with h|h|h|h|h|h|⟨hm,h⟩
    · exact ⟨0,.inl (by decide),fun _ z => ⟨z.1,z.2.1,z.2.2.1,hp _ h,z.2.2.2.2⟩⟩
    · exact ⟨1,.inl (by decide),fun _ z => ⟨z.1,z.2.1,z.2.2.1,hn _ h,z.2.2.2.2⟩⟩
    · exact ⟨2,.inl (by decide),fun _ z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,hp _ h,z.2.2.2.2.2⟩⟩
    · exact ⟨3,.inl (by decide),fun _ z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,hn _ h,z.2.2.2.2.2⟩⟩
    · exact ⟨4,.inl (by decide),fun _ z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,hp _ h⟩⟩
    · exact ⟨5,.inl (by decide),fun _ z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,hn _ h⟩⟩
    · exact ⟨6,.inr hm,fun _ z => ⟨z.1,hp _ h,z.2.2⟩⟩
  obtain ⟨i,hi,ip⟩ := i
  have sub (j : Fin 4) (hj : j.val < 3 ∨ m = .diagonal) :
      Certified m (root (axisNo i) (side i) (axis2 m j)) := by
    obtain ⟨e,he,eq⟩ := List.mem_map.mp (present m i j hi hj)
    simp only [Prod.mk.injEq] at eq
    rw [← eq.1, ← eq.2.1, ← eq.2.2]
    exact ok e he
  have rest : f.Has v.x ∧ f.Has v.y ∧ f.Has v.z := ⟨hf _ x,hf _ y,hf _ z⟩
  rcases face.2 with h|h|h|⟨hm,h⟩
  · exact ⟨_,sub 0 (.inl (by decide)),ip _ ⟨hp _ h,hl _ a,hf _ b,rest⟩⟩
  · refine ⟨_,sub 1 (.inl (by decide)),?_⟩
    cases m <;> exact ip ⟨l,l,pt 1,f,f,f⟩ ⟨hl _ s,hl _ a,hp _ h,rest⟩
  · refine ⟨_,sub 2 (.inl (by decide)),?_⟩
    cases m <;> exact ip ⟨l,l,pt (-1),f,f,f⟩ ⟨hl _ s,hl _ a,hn _ h,rest⟩
  · subst m
    exact ⟨_,sub 3 (.inr rfl),ip ⟨l,pt 1,f,f,f,f⟩ ⟨hl _ s,hp _ h,hf _ b,rest⟩⟩

def ray (m : Chart) (a b : ℝ) := ev (N m) + a • ev (X m) + b • ev (Y m)

theorem covered {m : Chart} (ok : Complete m) (R : Icosahedral.Sep.Mat) (hr : R ∈ SO3)
    (a b x y z : ℝ) (ha : 0 ≤ a) (hu : a ≤ cap m) (hb : |b| ≤ cap m)
    (hx : |x| ≤ cap m) (hy : |y| ≤ cap m) (hz : |z| ≤ cap m)
    (hd : m = .upper → -12*b*x + a*(10*y-4*a) - 9*b*b ≤ 0)
    (look : Looks R (ray m a b)) :
    ¬ RupPair R (R * (cayV (dir m x y z) * base m)) := by
  obtain ⟨v,h,hv,hf,hh,hc,ea,eb,ex,ey,ez,zero⟩ := normalize m a b x y z ha hu hb hx hy hz
  obtain ⟨p,hp,hin⟩ := boxes ok hv hf
  have high : (height m).Has h := by
    cases m <;> norm_num [cap,height,I.Has,unit] at hc ⊢ <;> constructor <;> linarith
  have dom (hm : m = .upper) : delta v ≤ 0 := by
    subst m
    rcases hh.eq_or_lt with eq|pos
    · simp [delta,zero eq.symm]; nlinarith [sq_nonneg v.b]
    · have ht := hd rfl
      rw [ea,eb,ex,ey] at ht
      change -12*(h*v.b)*(h*v.s*v.x) + (h*(v.s*v.a))*(10*(h*v.s*v.y)-4*(h*(v.s*v.a))) -
        9*(h*v.b)*(h*v.b) ≤ 0 at ht
      apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos pos)
      unfold delta
      linear_combination ht
  rw [ea,eb] at look
  have de : dir m x y z = shift m v h := by
    rw [ex,ey,ez]
    funext i
    simp [dir,shift,mix]; ring
  rw [de]
  exact sound hp hin high dom hr look

end
end Icosahedral.RID
end
