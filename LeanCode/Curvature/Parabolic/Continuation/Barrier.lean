import Curvature.Parabolic.Continuation.Barrier.Damping

/-!
# Whole-plane comparison with a prescribed exterior bound

Lemma 21.14 (`st:zero-strip:barrier`). A positive quadratic
perturbation of the comparison function forces each positive maximum
into a compact cylinder. The same constant works for both signs
and for zero amplitude or zero exponent.
-/

open Filter Metric Set
open scoped Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation.Barrier
open Graph (Plane Label)
open Weight (power power_pos)

variable {a b K N M : ℝ} {Ω : Set Plane} {w dt : Label → ℝ} {A : Label → RicciCoordinates.Mat 2}

private theorem attain {f : Label → ℝ} (hf : ContinuousOn f (Graph.strip (Icc a b)))
    {R : ℝ} (hR : ∀ t ∈ Icc a b, ∀ y, 0 < f (t,y) → ‖y‖ ≤ R)
    {t : ℝ} (ht : t ∈ Icc a b) {y : Plane} (hp : 0 < f (t,y)) :
    ∃ s ∈ Icc a b, ∃ x, 0 < f (s,x) ∧ ∀ u ∈ Icc a b, ∀ z, f (u,z) ≤ f (s,x) := by
  let S := Icc a b ×ˢ closedBall (0 : Plane) R
  have hm : (t,y) ∈ S := ⟨ht,mem_closedBall_zero_iff.mpr (hR t ht y hp)⟩
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have he : ContinuousOn f S := hf.mono fun _ hx => ⟨hx.1,mem_univ _⟩
  obtain ⟨⟨s,x⟩,hs,hh⟩ := hc.exists_isMaxOn ⟨_,hm⟩ he
  have hsx := hp.trans_le (hh hm)
  refine ⟨s,hs.1,x,hsx,fun u hu z => ?_⟩
  rcases le_or_gt (f (u,z)) 0 with hz|hz
  · exact hz.trans hsx.le
  exact hh (show (u,z) ∈ S from ⟨hu,mem_closedBall_zero_iff.mpr (hR u hu z hz)⟩)

namespace Data

variable (h : Data a b K N M Ω w dt A)

include h

theorem perturbed {δ σ : ℝ} (hδ : 0 < δ) (hσ : |σ| = 1) {t : ℝ}
    (ht : t ∈ Icc a b) (y : Plane) : damp a K N σ t * w (t,y) ≤ Z N M δ y := by
  let f := fun z : Label => damp a K N σ z.1 * w z - Z N M δ z.2
  have hf : ContinuousOn f (Graph.strip (Icc a b)) :=
    ((show Continuous (fun z : Label => damp a K N σ z.1) from by
      unfold damp; fun_prop).continuousOn.mul h.continuous).sub
        ((Z_smooth N M δ).continuous.comp continuous_snd).continuousOn
  have hle (s) (hs : s ∈ Icc a b) (x : Plane) : damp a K N σ s * w (s,x) ≤ |w (s,x)| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (damp_le h.hK N hσ hs.1))
  obtain ⟨B,hB⟩ := h.bounded
  have hR (s) (hs : s ∈ Icc a b) (x : Plane) (hp : 0 < f (s,x)) : ‖x‖ ≤ B/δ := by
    have hx : ‖x‖ ≤ power 2 x := by
      refine (Weight.norm_le x).trans ?_
      simpa only [Real.rpow_one,power] using!
        Real.rpow_le_rpow_of_exponent_le (Weight.one_le x) (by norm_num : (1:ℝ) ≤ 2)
    apply (le_div_iff₀' hδ).mpr
    exact (mul_le_mul_of_nonneg_left hx hδ.le).trans
      ((le_add_of_nonneg_left (mul_nonneg h.hM (power_pos (-N) x).le)).trans
        ((sub_pos.mp hp).le.trans ((hle s hs x).trans (hB s hs x))))
  by_contra! hgt
  obtain ⟨s,hs,x,hp,hm⟩ := attain hf hR ht (y := y) (sub_pos.mpr hgt)
  have hlt : Z N M δ x < damp a K N σ s * w (s,x) := sub_pos.mp hp
  have ha : a < s := by
    refine lt_of_le_of_ne hs.1 ?_
    rintro rfl
    rw [h.initial,mul_zero] at hlt
    exact (Z_pos h.hM hδ N x).not_ge hlt.le
  have hx : x ∈ Ω := by
    by_contra hn
    have hh := (hle s hs x).trans (h.outside s hs x hn)
    exact hlt.not_ge (hh.trans (le_add_of_nonneg_right (mul_nonneg hδ.le (power_pos _ _).le)))
  exact h.test hδ hs ha hx hlt hm

theorem signed {σ : ℝ} (hσ : |σ| = 1) {t : ℝ} (ht : t ∈ Icc a b) (y : Plane) :
    damp a K N σ t * w (t,y) ≤ M * power (-N) y := by
  let u := damp a K N σ t * w (t,y)
  let v := M * power (-N) y
  by_contra! hlt
  have hp := power_pos 2 y
  have hδ : 0 < ((u-v)/2) / power 2 y := div_pos (half_pos (sub_pos.mpr hlt)) hp
  have hh : u ≤ v + (((u-v)/2) / power 2 y) * power 2 y := h.perturbed hδ hσ ht y
  rw [div_mul_cancel₀ _ hp.ne'] at hh
  exact (not_lt.mpr (show u ≤ v by linarith only [hh])) hlt

theorem comparison {t : ℝ} (ht : t ∈ Icc a b) (y : Plane) :
    |w (t,y)| ≤ M * Real.exp (C K N * (t-a)) * power (-N) y := by
  have hp := h.signed (σ := 1) (by simp) ht y
  have hn := h.signed (σ := -1) (by simp) ht y
  simp only [damp,one_mul,neg_mul] at hp hn
  have he := abs_le.mpr ⟨neg_le.mp hn,hp⟩
  rw [abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at he
  exact he.trans_eq (by ring)

end Data
end Curvature.Parabolic.Continuation.Barrier
