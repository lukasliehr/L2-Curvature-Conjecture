import Curvature.Weighted.WeakCalculus.Partial
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Integration by parts with one relatively compact support

Lemma 17.2 (`st:xb-019:local-integration-by-parts`). Only the indicated
factor is extended smoothly by zero. The other representative has no
regularity requirement outside the open set.
-/

open Filter MeasureTheory Set
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace Curvature.Sobolev

variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} {f : V → E} {g : V → F}

def CompactIn (U : Set V) (f : V → E) : Prop :=
  ∃ K : Set V, IsCompact K ∧ K ⊆ U ∧ ∀ x ∈ U, x ∉ K → f x = 0

omit [NormedSpace ℝ V] [NormedSpace ℝ E] in
theorem compactIn_of_relative (hf : HasCompactSupport (U.restrict f)) : CompactIn U f := by
  refine ⟨Subtype.val '' tsupport (U.restrict f), hf.image continuous_subtype_val,
    Subtype.coe_image_subset _ _, fun x hx hK => ?_⟩
  exact image_eq_zero_of_notMem_tsupport (f := U.restrict f)
    (x := ⟨x, hx⟩) (fun h => hK ⟨_, h, rfl⟩)

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {μ : Measure V} [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem integral_of_local_pair (hU : IsOpen U) {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U)
    {u w : V → ℝ} (hu : ContinuousOn u U) (hu' : EqOn w u U)
    (hw : ∀ x ∉ K, w x = 0) :
    Integrable w μ ∧ IntegrableOn u U μ ∧ (∫ x, w x ∂μ) = ∫ x in U, u x ∂μ := by
  have hi : Integrable w μ :=
    (integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.mpr hw)).mp
      (((hu.congr hu').mono hKU).integrableOn_compact hK)
  have he : w =ᵐ[μ.restrict U] u := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx using hu' hx
  refine ⟨hi, hi.integrableOn.congr he, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    (f := w) (fun x hx => hw x (fun y => hx (hKU y)))]
  exact integral_congr_ae he

private theorem ibp_left (B : E →L[ℝ] F →L[ℝ] ℝ) (v : V)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U)
    (hk : CompactIn U f) :
    IntegrableOn (fun x => B (f x) (fderiv ℝ g x v)) U μ ∧
    IntegrableOn (fun x => B (fderiv ℝ f x v) (g x)) U μ ∧
    (∫ x in U, B (f x) (fderiv ℝ g x v) ∂μ) =
      -(∫ x in U, B (fderiv ℝ f x v) (g x) ∂μ) := by
  obtain ⟨K, hK, hs, hz⟩ := hk
  let a := U.indicator f
  have he : EqOn a f U := eqOn_indicator
  have ha (x) (hx : x ∉ K) : a x = 0 := by
    by_cases h : x ∈ U
    · exact (he h).trans (hz x h hx)
    · exact indicator_of_notMem h _
  have hev (x) (hx : x ∉ K) : a =ᶠ[𝓝 x] fun _ => 0 :=
    eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => ha y hy
  have hda (x) (hx : x ∉ K) : fderiv ℝ a x v = 0 := by
    rw [(hev x hx).fderiv_eq, fderiv_const_apply, zero_apply]
  have hdf : ContinuousOn (fun x => fderiv ℝ f x v) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hdg : ContinuousOn (fun x => fderiv ℝ g x v) U :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  obtain ⟨h₁, hi, he₁⟩ := integral_of_local_pair (μ := μ) hU hK hs
    ((B.continuous.comp_continuousOn hf.continuousOn).clm_apply hdg)
    (w := fun x => B (a x) (fderiv ℝ g x v))
    (fun x hx => by dsimp; rw [he hx]) (fun x hx => by simp [ha x hx])
  obtain ⟨h₂, hj, he₂⟩ := integral_of_local_pair (μ := μ) hU hK hs
    ((B.continuous.comp_continuousOn hdf).clm_apply hg.continuousOn)
    (w := fun x => B (fderiv ℝ a x v) (g x))
    (fun x hx => by dsimp; rw [(he.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq])
    (fun x hx => by simp [hda x hx])
  have h₃ := (integral_of_local_pair (μ := μ) hU hK hs
    ((B.continuous.comp_continuousOn hf.continuousOn).clm_apply hg.continuousOn)
    (w := fun x => B (a x) (g x))
    (fun x hx => by dsimp; rw [he hx]) (fun x hx => by simp [ha x hx])).1
  refine ⟨hi, hj, ?_⟩
  simp only [Function.comp_apply] at he₁ he₂
  rw [← he₁, ← he₂]
  refine integral_bilinear_fderiv_right_eq_neg_left_of_integrable h₂ h₁ h₃ ?_ ?_
  · intro x _
    by_cases hx : x ∈ U
    · exact ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).congr_of_eventuallyEq
        (he.eventuallyEq_of_mem (hU.mem_nhds hx))
    · exact (differentiableAt_const _).congr_of_eventuallyEq (hev x (mt (@hs x) hx))
  · intro x hx
    have ht : tsupport a ⊆ K :=
      closure_minimal (Function.support_subset_iff'.mpr ha) hK.isClosed
    exact (hg.contDiffAt (hU.mem_nhds (hs (ht hx)))).differentiableAt one_ne_zero

theorem local_bilinear_ibp (B : E →L[ℝ] F →L[ℝ] ℝ) (v : V)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U)
    (hk : CompactIn U f ∨ CompactIn U g) :
    IntegrableOn (fun x => B (f x) (fderiv ℝ g x v)) U μ ∧
    IntegrableOn (fun x => B (fderiv ℝ f x v) (g x)) U μ ∧
    (∫ x in U, B (f x) (fderiv ℝ g x v) ∂μ) =
      -(∫ x in U, B (fderiv ℝ f x v) (g x) ∂μ) := by
  rcases hk with h | h
  · exact ibp_left B v hU hf hg h
  · obtain ⟨hi, hj, he⟩ := ibp_left (μ := μ) B.flip v hU hg hf h
    exact ⟨hj, hi, neg_eq_iff_eq_neg.mp he.symm⟩

theorem local_integration_by_parts {f g : V → ℝ} (v : V) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) (hk : CompactIn U f ∨ CompactIn U g) :
    IntegrableOn (fun x => f x * fderiv ℝ g x v) U μ ∧
    IntegrableOn (fun x => fderiv ℝ f x v * g x) U μ ∧
    (∫ x in U, f x * fderiv ℝ g x v ∂μ) = -(∫ x in U, fderiv ℝ f x v * g x ∂μ) :=
  local_bilinear_ibp (ContinuousLinearMap.mul ℝ ℝ) v hU hf hg hk

theorem local_inner_ibp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {f g : V → G} (v : V) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hg : ContDiffOn ℝ 1 g U) (hk : CompactIn U f ∨ CompactIn U g) :
    IntegrableOn (fun x => ⟪f x, fderiv ℝ g x v⟫) U μ ∧
    IntegrableOn (fun x => ⟪fderiv ℝ f x v, g x⟫) U μ ∧
    (∫ x in U, ⟪f x, fderiv ℝ g x v⟫ ∂μ) = -(∫ x in U, ⟪fderiv ℝ f x v, g x⟫ ∂μ) :=
  local_bilinear_ibp (innerSL ℝ) v hU hf hg hk

end Curvature.Sobolev
