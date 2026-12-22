import Curvature.Optical.ParallelFrame.RaySup.Bundle
import Curvature.Wave.EnergyBound

/-!
# The integrating factor in a real metric bundle

Lemma `st:fm093-2:metric-gronwall`. The time connection is only
used to differentiate the squared norm. Use local C¹ representatives
at the endpoints, with the equality of representatives on the
given interval. The two coefficients can be merely integrable.
-/

open Filter MeasureTheory Module Set Bundle FiberBundle Manifold IsManifold
open scoped Bundle ContDiff Topology Manifold RealInnerProductSpace Real
noncomputable section

namespace Curvature.Optical.MetricGronwall

variable {s : ℝ} {a f : ℝ → ℝ} {V : ℝ → Type*} [∀ t, NormedAddCommGroup (V t)]
    [∀ t, InnerProductSpace ℝ (V t)] {W D : ∀ t, V t}

local notation "J" => Icc (0:ℝ) s

private theorem increase (hs : 0 ≤ s) {t : ℝ} (ht : t ∈ J)
    (ha : IntegrableOn a J) (hn : ∀ u ∈ J, 0 ≤ a u) :
    (∫ u in (0:ℝ)..t, a u) ≤ ∫ u in (0:ℝ)..s, a u := by
  refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr ha)
  exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu => hn u (Ioc_subset_Icc_self hu)

/-- The scalar argument applies in varying fibres. The differential
identity is derived below from the metric tensor of a connection. -/
theorem estimate (hs : 0 ≤ s)
    (hc : ContDiffOn ℝ 1 (fun t => ‖W t‖^2) J)
    (hd : ∀ t ∈ J, HasDerivWithinAt (fun r => ‖W r‖^2) (2 * ⟪D t,W t⟫) J t)
    (ha : IntegrableOn a J) (ha₀ : ∀ t ∈ J, 0 ≤ a t)
    (hf : IntegrableOn f J) (hf₀ : ∀ t ∈ J, 0 ≤ f t)
    (hine : ∀ᵐ t ∂volume.restrict J, ‖D t‖ ≤ a t * ‖W t‖ + f t) (t : ℝ) (ht : t ∈ J) :
    ‖W t‖ ≤ Real.exp (∫ u in (0:ℝ)..s, a u) * (‖W 0‖ + ∫ u in (0:ℝ)..s, f u) := by
  rcases hs.eq_or_lt with h|hs
  · have he : t = 0 := le_antisymm (ht.2.trans_eq h.symm) ht.1
    subst t
    simp [← h]
  let E (u : ℝ) := ‖W u‖^2
  let β (u : ℝ) := 2 * f u
  have hβ : IntegrableOn β J := hf.integrable.const_mul 2
  have he : AEStronglyMeasurable E (volume.restrict J) :=
    hc.continuousOn.aestronglyMeasurable measurableSet_Icc
  have hp (u : ℝ) (_ : u ∈ J) : 0 ≤ E u := sq_nonneg _
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn hc.continuousOn).bddAbove
  have hB (u : ℝ) (hu : u ∈ J) : E u ≤ K := hK (mem_image_of_mem _ hu)
  have hi := Wave.integrable_energyRate he hp hB ha hβ
  have hrate : derivWithin E J ≤ᵐ[volume.restrict J] Wave.energyRate E a β := by
    filter_upwards [hine,ae_restrict_mem measurableSet_Icc] with u hu hx
    rw [show derivWithin E J u = _ from (hd u hx).derivWithin (uniqueDiffOn_Icc hs u hx),
      Wave.energyRate]
    dsimp only [E,β]
    rw [Real.sqrt_sq (norm_nonneg _)]
    have hb := (le_abs_self _).trans ((abs_real_inner_le_norm (D u) (W u)).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
    linarith only [hb]
  have hi' (r : ℝ) (hr : r ∈ J) :
      E r + 0 ≤ E 0 + ∫ u in (0:ℝ)..r, 2 * a u * E u + β u * √(E u) := by
    have hh : Icc (0:ℝ) r ⊆ J := Icc_subset_Icc_right hr.2
    have hD : ContinuousOn (derivWithin E J) J :=
      hc.continuousOn_derivWithin (uniqueDiffOn_Icc hs) le_rfl
    have hI : IntervalIntegrable (derivWithin E J) volume 0 r := (hD.mono hh).intervalIntegrable_of_Icc hr.1
    have hdiff (u : ℝ) (hu : u ∈ Ioo 0 r) : HasDerivAt E (derivWithin E J u) u := by
      have h := hd u (hh (Ioo_subset_Icc_self hu))
      exact (h.hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le hr.2))).congr_deriv
        (h.derivWithin (uniqueDiffOn_Icc hs u (hh (Ioo_subset_Icc_self hu)))).symm
    rw [add_zero,← sub_le_iff_le_add',← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      hr.1 (hc.continuousOn.mono hh) hdiff hI]
    exact intervalIntegral.integral_mono_ae_restrict hr.1 hI
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hi.mono_set hh))
      (hrate.filter_mono (ae_mono (Measure.restrict_mono_set _ hh)))
  have hb := Wave.integrating_factor (Φ := fun _ => 0) hs.le he hp ⟨K,hB⟩
    (fun _ _ => le_rfl) ha ha₀ hβ (fun u hu => mul_nonneg zero_le_two (hf₀ u hu)) hi' t ht
  simp only [add_zero,E,Real.sqrt_sq (norm_nonneg _),β,intervalIntegral.integral_const_mul,
    one_div,inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)] at hb
  exact hb.trans (mul_le_mul (Real.exp_le_exp.mpr (increase hs.le ht ha ha₀))
    (add_le_add le_rfl (increase hs.le ht hf hf₀))
    (add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg ht.1
      fun x hx => hf₀ _ (Icc_subset_Icc_right ht.2 hx))) (Real.exp_pos _).le)

local notation "I" => 𝓘(ℝ,ℝ)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

def Section (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace (TotalSpace E V)] [FiberBundle E V] [VectorBundle ℝ E V]
    [ContMDiffVectorBundle 1 E V I] [IsContMDiffRiemannianBundle I 1 E V]
    (s : ℝ) (W D : ∀ t, V t) : Prop :=
  ∀ t ∈ Icc 0 s, ∃ (U : ∀ r, V r) (C : CovariantDerivative I E V),
    ContMDiffAt I ((I).prod 𝓘(ℝ,E)) 1 (T% U) t ∧ C.derivMetricTensor t = 0 ∧
      (∀ᶠ r in 𝓝[Icc 0 s] t, U r = W r) ∧ C U t (1:ℝ) = D t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace (TotalSpace E V)] [FiberBundle E V] [VectorBundle ℝ E V]
    [ContMDiffVectorBundle 1 E V I] [IsContMDiffRiemannianBundle I 1 E V]

theorem Section.square (h : Section E s W D) :
    ContDiffOn ℝ 1 (fun t => ‖W t‖^2) J ∧
    ∀ t ∈ J, HasDerivWithinAt (fun r => ‖W r‖^2) (2 * ⟪D t,W t⟫) J t := by
  have hh (t : ℝ) (ht : t ∈ J) :
      ContDiffWithinAt ℝ 1 (fun r => ‖W r‖^2) J t ∧
      HasDerivWithinAt (fun r => ‖W r‖^2) (2 * ⟪D t,W t⟫) J t := by
    obtain ⟨U,C,hu,hc,he,hd⟩ := h t ht
    have hU : ContDiffAt ℝ 1 (fun r => ‖U r‖^2) t := by
      simpa only [real_inner_self_eq_norm_sq] using!
        contMDiffAt_iff_contDiffAt.mp (ContMDiffAt.inner_bundle (b := id) (v := U) (w := U) hu hu)
    have hEq : (fun r => ‖W r‖^2) =ᶠ[𝓝[J] t] fun r => ‖U r‖^2 :=
      he.mono fun x hr => congrArg (fun y : V x => ‖y‖^2) hr.symm
    have h₀ := C.derivMetricTensor_apply (σ := U) (τ := U)
      (X := fun _ => (1:ℝ)) t (hu.mdifferentiableAt one_ne_zero) (hu.mdifferentiableAt one_ne_zero)
    rw [hc,zero_apply,zero_apply,zero_apply] at h₀
    simp only [mvfderiv,mfderiv_eq_fderiv,real_inner_self_eq_norm_sq,hd,he.self_of_nhdsWithin ht,
      real_inner_comm (W t) (D t)] at h₀
    refine ⟨hU.contDiffWithinAt.congr_of_eventuallyEq_of_mem hEq ht,?_⟩
    have hu' := (hU.differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt
    refine (hu'.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEq ht).congr_deriv ?_
    change 0 = fderiv ℝ (fun x => ‖U x‖^2) t 1 - ⟪W t,D t⟫ - ⟪W t,D t⟫ at h₀
    rw [real_inner_comm]
    linarith only [h₀]
  exact ⟨fun t ht => (hh t ht).1,fun t ht => (hh t ht).2⟩

theorem metric_gronwall (hs : 0 ≤ s) (h : Section E s W D)
    (ha : IntegrableOn a J) (ha₀ : ∀ t ∈ J, 0 ≤ a t)
    (hf : IntegrableOn f J) (hf₀ : ∀ t ∈ J, 0 ≤ f t)
    (hine : ∀ᵐ t ∂volume.restrict J, ‖D t‖ ≤ a t * ‖W t‖ + f t) :
    (⨆ t : ↥(Icc (0:ℝ) s), ‖W t.val‖) ≤ Real.exp (∫ u in (0:ℝ)..s, a u) * (‖W 0‖ + ∫ u in (0:ℝ)..s, f u) := by
  obtain ⟨hc,hd⟩ := h.square
  letI : Nonempty ↥(Icc (0:ℝ) s) := ⟨⟨0,left_mem_Icc.mpr hs⟩⟩
  exact ciSup_le fun t => estimate hs hc hd ha ha₀ hf hf₀ hine t t.property

end Curvature.Optical.MetricGronwall
