import Curvature.Extension.Classical.Interior.Basic
import Curvature.Extension.Classical.Interior.Kernels.Bounds
import Curvature.Measure.TestConvolution

/-!
# Local smoothing by the paired kernel

Part 8, Lemma 42.11. All derivatives can be put on the smooth source
when its support lies in the bounded outer shell. For merely integrable
smooth sources we justify linearity by splitting near and far from the
singular point.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Curvature.Extension.Classical.Interior

open Sobolev

attribute [local instance] kernelENorm

private theorem local_compact {f : X → SourceValue} (h : tsupport f ⊆ (shellG : Set X)) :
    HasCompactSupport f :=
  (isCompact_closedBall (0 : X) 8).of_isClosed_subset (isClosed_tsupport _)
    (fun _ hx ↦ mem_closedBall_zero_iff.mpr (h hx).2.le)

private theorem local_eq (a : Radial.Dir) (f : X → SourceValue) (x : X) :
    (∫ y, pairedKernel a (x-y) (f y)) = ∫ y, pairedKernel a y (f (x-y)) := by
  have he := integral_sub_left_eq_self (fun y ↦ pairedKernel a (x-y) (f y)) volume x
  simpa only [sub_sub_cancel] using he.symm

private theorem local_one (a : Radial.Dir) (f : X → SourceValue)
    (h : ContDiff ℝ ∞ f) (ht : tsupport f ⊆ (shellG : Set X)) :
    ContDiff ℝ ∞ (fun x ↦ ∫ y, pairedKernel a (x-y) (f y)) ∧
    ∀ (m : ℕ) (σ : Fin m → X) x,
      jet σ (fun z ↦ ∫ y, pairedKernel a (z-y) (f y)) x =
        ∫ y, pairedKernel a (x-y) (jet σ f y) := by
  let B : KernelValue →L[ℝ] SourceValue →L[ℝ] CorrectionValue := ContinuousLinearMap.id ℝ _
  obtain ⟨-, hc, he⟩ := test_convolution (V := X) (E := KernelValue) (F := SourceValue)
    (G := CorrectionValue) (L := pairedKernel a) B (pairedKernel_locallyIntegrable a) h (local_compact ht)
  let g := fun x ↦ ∫ y, pairedKernel a y (f (x-y))
  have hg : ContDiff ℝ ∞ g := hc
  simp_rw [local_eq]
  refine ⟨hg, fun m σ x ↦ ?_⟩
  have hle := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have h₁ : directional (List.ofFn σ) g x = jet σ g x :=
    directional_eq_iteratedFDeriv isOpen_univ (hg.of_le hle).contDiffOn le_rfl σ (mem_univ x)
  have h₂ : directional (List.ofFn σ) f = jet σ f :=
    funext fun _ ↦ directional_eq_iteratedFDeriv isOpen_univ (h.of_le hle).contDiffOn le_rfl σ
      (mem_univ _)
  rw [← h₂]
  exact h₁.symm.trans (he (List.ofFn σ) x).2

theorem kernel_local_smooth (w : Radial.Dir → X → SourceValue)
    (h : ∀ a, ContDiff ℝ ∞ (w a)) (ht : ∀ a, tsupport (w a) ⊆ (shellG : Set X)) :
    ContDiff ℝ ∞ (shellConvolve w) :=
  ContDiff.sum (f := fun a x ↦ ∫ y, pairedKernel a (x-y) (w a y))
    fun a _ ↦ (local_one a _ (h a) (ht a)).1

theorem kernel_local_derivative {m : ℕ} (w : Radial.Dir → X → SourceValue)
    (h : ∀ a, ContDiff ℝ ∞ (w a)) (ht : ∀ a, tsupport (w a) ⊆ (shellG : Set X))
    (σ : Fin m → X) : jet σ (shellConvolve w) = shellConvolve (fun a ↦ jet σ (w a)) := by
  funext x
  let T := fun a (x : X) ↦ ∫ y, pairedKernel a (x-y) (w a y)
  have hc (a) : ContDiffAt ℝ m (T a) x :=
    ((local_one a _ (h a) (ht a)).1.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).contDiffAt
  change iteratedFDeriv ℝ m (fun x ↦ ∑ a, T a x) x σ = _
  rw [iteratedFDeriv_fun_sum_apply (fun a _ ↦ hc a), sum_apply]
  exact Finset.sum_congr rfl fun a _ ↦ (local_one a _ (h a) (ht a)).2 m σ x

private theorem integrable_kernel_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : X → E →L[ℝ] F) (hk : LocallyIntegrable K)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, 1 ≤ ‖z‖ → ‖K z‖ ≤ C)
    (f : X → E) (hf : Continuous f) (hi : Integrable f) (x : X) :
    Integrable (fun y ↦ K (x-y) (f y)) := by
  obtain ⟨C, hC, h⟩ := hb
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hf.continuousOn
  have ht : MeasurePreserving (fun y ↦ x-y) volume volume :=
    (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hc : Continuous (fun p : (E →L[ℝ] F) × E ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hme : AEStronglyMeasurable (fun y ↦ K (x-y) (f y)) volume :=
    hc.comp_aestronglyMeasurable
      ((hk.aestronglyMeasurable.comp_measurePreserving ht).prodMk hf.aestronglyMeasurable)
  let B := closedBall (0 : X) 1
  have hki : IntegrableOn K B volume := hk.integrableOn_isCompact (isCompact_closedBall _ _)
  have hkii := IntegrableOn.integrable_indicator (f := K) (s := B) (μ := volume) hki
    (show MeasurableSet B from measurableSet_closedBall)
  have hnear := ht.integrable_comp_of_integrable (g := B.indicator K) hkii
  apply ((hnear.norm.mul_const M).norm.add (hi.norm.const_mul C)).mono' hme
  refine .of_forall fun y ↦ ?_
  rw [Pi.add_apply, Function.comp_apply]
  refine ((K (x-y)).le_opNorm _).trans ?_
  rcases le_total ‖x-y‖ 1 with hy | hy
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]
    have hy' : y ∈ closedBall x 1 := by rw [mem_closedBall, dist_comm, dist_eq_norm]; exact hy
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hC (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left (hM y hy') (norm_nonneg _)).trans (le_abs_self _)
  · exact le_add_of_nonneg_of_le (norm_nonneg _)
      (mul_le_mul_of_nonneg_right (h _ hy) (norm_nonneg _))

/-- The singularity is locally integrable and the kernel is bounded on
the complement of the unit ball. The unweighted L¹ source suffices. -/
theorem kernel_local_integrable (w : Radial.Dir → X → SourceValue)
    (hw : ∀ a, ContDiff ℝ ∞ (w a)) (hi : ∀ a, Integrable (w a)) (a : Radial.Dir) (x : X) :
    Integrable (fun y ↦ pairedKernel a (x-y) (w a y)) :=
  integrable_kernel_apply (E := SourceValue) (F := CorrectionValue) (pairedKernel a)
    (pairedKernel_locallyIntegrable a) (pairedKernel_away a) (w a) (hw a).continuous (hi a) x

theorem kernel_add (w u : Radial.Dir → X → SourceValue)
    (hw : ∀ a, ContDiff ℝ ∞ (w a)) (hu : ∀ a, ContDiff ℝ ∞ (u a))
    (hi : ∀ a, Integrable (w a)) (hj : ∀ a, Integrable (u a)) :
    shellConvolve (w+u) = shellConvolve w + shellConvolve u := by
  funext x
  rw [Pi.add_apply, shellConvolve, shellConvolve, shellConvolve, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.add_apply, map_add]
  exact integral_add (kernel_local_integrable w hw hi a x) (kernel_local_integrable u hu hj a x)

end Curvature.Extension.Classical.Interior
