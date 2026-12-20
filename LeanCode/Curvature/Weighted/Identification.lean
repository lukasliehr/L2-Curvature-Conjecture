import Curvature.Weighted.Complete
import Curvature.Weighted.Components
import Curvature.Weighted.Background.Volume

/-!
# Identifications of weighted classes

Definition 5.8, `st:weighted:spaces`. Order zero is exactly a single
weighted L² condition, with no derivative or local integrability
hypothesis left to check. The class near infinity depends only on the
representative in the exterior.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Weighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Region} {s : ℕ} {δ : ℝ} {f g : X → E}

theorem memL2Weight_iff :
    MemL2Weight Ω δ f ↔ MemLp (fun x => factor δ 0 x • f x) 2 (vol Ω) := by
  constructor
  · intro h
    have hm := h.partial_mem (zeroIndex 0)
    rw [zeroIndex_val] at hm
    unfold weightedPartial at hm
    rwa [derivative_zero] at hm
  · intro hm
    refine ⟨localSobolev_zero.mpr ?_, (weightedNorm_zero Ω δ f).trans_lt hm.2⟩
    refine (unweight_local δ 0 (hm.toLp _)).congr ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [unweight, hx, inv_smul_smul₀ (factor_pos _ _ _).ne']

theorem MemNearInfinity.congr {R : ℝ} (h : MemNearInfinity R s δ f)
    (he : f =ᵐ[vol (exterior R)] g) : MemNearInfinity R s δ g := by
  obtain ⟨hR, hf, a, b, η, ha, hb, hη, hm⟩ := h
  refine ⟨hR, hf.congr he, a, b, η, ha, hb, hη, hm.congr ?_⟩
  rw [vol, Opens.coe_top, Measure.restrict_univ]
  filter_upwards [(ae_restrict_iff' (exterior R).isOpen.measurableSet).mp he] with x hx
  by_cases h : x ∈ (exterior R : Set X)
  · rw [indicator_of_mem h, indicator_of_mem h, hx h]
  · rw [indicator_of_notMem h, indicator_of_notMem h]

/-- Passing between a.e.-equal representatives neither changes membership
nor the corresponding point in the Hilbert space. -/
theorem MemWeighted.toHs_eq_iff (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (hf : MemWeighted Ω s δ f) (hg : MemWeighted Ω s δ g) :
    hf.toHs 𝕜 = hg.toHs 𝕜 ↔ f =ᵐ[vol Ω] g := by
  constructor
  · intro he
    exact (hf.repr_toHs 𝕜).symm.trans (he.symm ▸ hg.repr_toHs 𝕜)
  · intro he
    exact Hs.ext ((hf.repr_toHs 𝕜).trans (he.trans (hg.repr_toHs 𝕜).symm))

theorem Hs.toHs_repr {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (u : Hs 𝕜 E Ω s δ) : (Hs.mem u).toHs 𝕜 = u :=
  Hs.ext ((Hs.mem u).repr_toHs 𝕜)

/-- A finite real or complex target can always be used with an intrinsic
orthonormal basis. The unweighted integer norm has the same additivity
over components as the weighted one. -/
theorem unweightedSq_coordinates {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [InnerProductSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] (b : OrthonormalBasis ι 𝕜 E)
    (hf : LocalSobolev Ω s f) :
    unweightedSq Ω s f = ∑ i, unweightedSq Ω s (fun x => coordinate b i (f x)) := by
  unfold unweightedSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eLpNorm_sq_coordinates b (hf.derivative_local α).aestronglyMeasurable]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (eLpNorm_congr_ae (derivative_coordinate b hf α i).symm)

end Curvature.Weighted
