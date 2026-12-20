import Curvature.Extension.Radial.RightInverse.Testing.Fubini
import Curvature.Extension.Classical.Weight
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Absolute integrability for the weighted sources

Part 5, Theorem 25.6 (`sc:ce-radial:momentum-right-inverse`). If the
output variable is confined to a compact set, distant sources contribute
an integrable tail. This permits testing the full weighted convolution
directly, including inputs without bounded support.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace

namespace Curvature.Extension.Radial

open Classical (p p_pos p_continuous)

private theorem inverse_square_memLp : MemLp (fun x : X ↦ (p x ^ 2)⁻¹) 2 := by
  have hc : Continuous (fun x : X ↦ (p x ^ 2)⁻¹) :=
    (p_continuous.pow 2).inv₀ (fun x ↦ pow_ne_zero _ (p_pos x).ne')
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hi := integrable_one_add_norm (E := X) (μ := volume)
    (by norm_num [X, Weighted.X, Sobolev.Domain] : (Module.finrank ℝ X : ℝ) < 4)
  refine hi.congr (.of_forall fun x ↦ ?_)
  change p x ^ (-(4:ℝ)) = ‖(p x ^ 2)⁻¹‖ ^ 2
  rw [Real.rpow_neg (p_pos x).le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
    Real.rpow_natCast, Real.norm_of_nonneg (by positivity), inv_pow, ← pow_mul]

theorem integrable_weighted_source {f : X → ℝ} (hf : MemLp (fun x ↦ p x • f x) 2 volume) :
    LocallyIntegrable f ∧ Integrable (fun y ↦ ‖f y‖ / p y) := by
  have hc := p_continuous.inv₀ (fun x ↦ (p_pos x).ne')
  have hm : AEStronglyMeasurable f volume := by
    refine (hc.aestronglyMeasurable.smul hf.1).congr (.of_forall fun x ↦ ?_)
    exact inv_smul_smul₀ (p_pos x).ne' _
  have h : MemLp f 2 := by
    refine hf.of_le hm (.of_forall fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (p_pos x).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
  refine ⟨h.locallyIntegrable (by norm_num), ?_⟩
  apply (inverse_square_memLp.integrable_mul hf.norm).congr
  refine .of_forall fun x ↦ ?_
  rw [Pi.mul_apply, norm_smul, Real.norm_of_nonneg (p_pos x).le]
  have hx := (p_pos x).ne'
  field_simp

private theorem kernel_tail {g : ℕ} (hg : g = 1 ∨ g = 2)
    {k : X → ℝ} (hk : Homogeneous ((g : ℤ)-3) k) (h0 : k 0 = 0)
    (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ k x) {M : ℝ} (hM : 0 < M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, ‖x‖ < M → M + 1 < ‖y‖ → ‖k (x-y)‖ ≤ B / p y := by
  obtain ⟨C, hC, h⟩ := homogeneous_size hk h0 hs
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨C * (M+2), by positivity, ?_⟩
  intro x y hx hy
  have hd : ‖y‖ - ‖x‖ ≤ ‖x-y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have hu : 1 ≤ ‖x-y‖ := by linarith
  have hw : p y ≤ (M+2) * ‖x-y‖ := by
    unfold p
    nlinarith
  have hr : -(3 - (g:ℝ)) ≤ -1 := by rcases hg with rfl | rfl <;> norm_num
  refine (h _).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hu hr) hC₀.le).trans ?_)
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ (zero_lt_one.trans_le hu) (p_pos y),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hw hC₀.le

theorem weighted_kernel_integrable {g : ℕ} (hg : g = 1 ∨ g = 2)
    {k : X → ℝ} (hk : Homogeneous ((g : ℤ)-3) k) (h0 : k 0 = 0)
    (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ k x)
    {f : X → ℝ} (hf : MemLp (fun x ↦ p x • f x) 2 volume)
    (A : Set X) (hA : IsCompact A) :
    IntegrableOn (fun q : X × X ↦ k (q.1-q.2) * f q.2)
      (A ×ˢ univ) (volume.prod volume) := by
  obtain ⟨M, hM, hm⟩ := hA.isBounded.exists_pos_norm_lt
  obtain ⟨B, hB, htail⟩ := kernel_tail hg hk h0 hs hM
  have hl := homogeneous_locallyIntegrable hg hk h0 hs
  obtain ⟨hi, hfar⟩ := integrable_weighted_source hf
  let S := closedBall (0 : X) (M+1)
  have hc : IsCompact S := isCompact_closedBall _ _
  have hS : HasCompactSupport (S.indicator f) :=
    HasCompactSupport.of_support_subset_isCompact hc (Function.support_subset_iff'.mpr
      fun _ hy ↦ indicator_of_notMem hy _)
  have hnear := compact_kernel_integrable hl
    ((hi.integrableOn_isCompact hc).integrable_indicator hc.measurableSet) hS A hA
  have hfar' : IntegrableOn (fun q : X × X ↦ B * (‖f q.2‖ / p q.2))
      (A ×ˢ univ) (volume.prod volume) := by
    haveI : IsFiniteMeasure (volume.restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hA.measure_lt_top⟩
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    exact (hfar.const_mul B).comp_snd _
  have hmeas : AEStronglyMeasurable (fun q : X × X ↦ k (q.1-q.2) * f q.2)
      (volume.prod volume) :=
    (hl.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub volume volume)).mul
      (hi.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  apply (Integrable.add (Integrable.norm hnear) hfar').mono' hmeas.restrict
  filter_upwards [ae_restrict_mem (hA.measurableSet.prod MeasurableSet.univ)] with q hq
  have hp := p_pos q.2
  by_cases hy : q.2 ∈ S
  · rw [Pi.add_apply, indicator_of_mem hy]
    exact le_add_of_nonneg_right (by positivity)
  · have hy' : M + 1 < ‖q.2‖ := lt_of_not_ge (fun h ↦ hy (mem_closedBall_zero_iff.mpr h))
    rw [norm_mul]
    refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    have h := mul_le_mul_of_nonneg_right (htail q.1 q.2 (hm _ hq.1) hy') (norm_nonneg (f q.2))
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using h

end Curvature.Extension.Radial
