import Curvature.Weighted.Locality
import Curvature.Weighted.Multiplier

/-!
# Restriction of derivatives to the full input chart

For `st:fd203-3:cut` the support of χ lies in the open input
domain V. Thus the product is smooth on all of space regardless
of the values chosen for the input outside V. Its derivatives
are exactly the zero extensions of the chart derivatives.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.WaveAtlas.CutoffEstimates

open Weighted
open Sobolev (axis)
open Mixed (derivs subindices mem_subindices binomial)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {χ : X → ℝ} {V : Region} {f k : X → E}
    {α β : Weighted.Index} {s j : ℕ}


omit [CompleteSpace E] in
theorem smooth (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ V) (hf : ContDiffOn ℝ ∞ f V) :
    ContDiff ℝ ∞ (χ • f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ V
  · exact hχ.contDiffAt.smul (hf.contDiffAt (V.isOpen.mem_nhds hx))
  apply contDiffAt_const.congr_of_eventuallyEq
  have he := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))
  filter_upwards [he] with y hy
  rw [Pi.smul_apply',hy,Pi.zero_apply,zero_smul]

omit [CompleteSpace E] in
theorem local_all (hf : ContDiffOn ℝ ∞ f V) (s : ℕ) : LocalSobolev V s f :=
  classical_localSobolev (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))

theorem restrict_partial (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ V)
    (hf : ContDiffOn ℝ ∞ f V) (α : Weighted.Index) :
    derivative ⊤ α (χ • f) =ᵐ[volume] (V : Set X).indicator (derivative V α (χ • f)) := by
  have he : (V : Set X).indicator (χ • f) = χ • f := by
    funext x
    by_cases hx : x ∈ V
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx,Pi.smul_apply',
      image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),zero_smul]
  have hz : (χ • f) =ᵐ[volume.restrict ((V : Set X) \ tsupport χ)] 0 := by
    filter_upwards [ae_restrict_mem (V.isOpen.measurableSet.diff (isClosed_tsupport χ).measurableSet)]
      with x hx
    rw [Pi.smul_apply',image_eq_zero_of_notMem_tsupport hx.2,zero_smul,Pi.zero_apply]
  have ht := local_all (hχ.contDiffOn.smul hf) (degree α)
  have hh := ht.derivative_extend_closed (isClosed_tsupport χ) hs hz
    (le_rfl : degree α ≤ degree α)
  change derivative ⊤ α ((V : Set X).indicator (χ • f)) =ᵐ[volume] _ at hh
  rwa [he] at hh

theorem restrict_norm (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ V)
    (hf : ContDiffOn ℝ ∞ f V) (α : Weighted.Index) :
    eLpNorm (derivative ⊤ α (χ • f)) 2 (vol ⊤) =
      eLpNorm (derivative V α (χ • f)) 2 (vol V) := by
  rw [vol_top,eLpNorm_congr_ae (restrict_partial hχ hs hf α),
    eLpNorm_indicator_eq_eLpNorm_restrict V.isOpen.measurableSet]

theorem restrict_weighted (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ V)
    (hf : ContDiffOn ℝ ∞ f V) (s : ℕ) (δ : ℝ) :
    weightedNorm ⊤ s δ (χ • f) = weightedNorm V s δ (χ • f) := by
  refine congrArg (· ^ (1/2:ℝ)) (Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) ?_)
  rw [vol_top,vol,← eLpNorm_indicator_eq_eLpNorm_restrict V.isOpen.measurableSet]
  apply eLpNorm_congr_ae
  filter_upwards [restrict_partial hχ hs hf a.val] with x hx
  by_cases h : x ∈ V <;> simp [weightedPartial,hx,h]

end Curvature.WaveAtlas.CutoffEstimates
