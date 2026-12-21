import Curvature.Initial.ForcedStrip.Measurable.Tests
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lower semicontinuity of extended horizontal norms

Lemma `st:fb062-2:leaf-measurability`. On the compact support of
any one test the continuous field admits a common bound for all
times. Arbitrary intersections of the resulting closed conditions
give every finite sublevel. The infinite sublevel is the whole
interval, including times when no representative exists.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Initial.ForcedStrip.Measurable
open Parabolic.Graph (Plane)
open Sobolev.VectorDistribution (Test)
open Norms (size)
open Continuity (times)

variable {J : Type*} [TopologicalSpace J] [CompactSpace J] [FirstCountableTopology J]
    {G : J × Plane → ℂ} (hG : Continuous G)

omit [CompactSpace J] [FirstCountableTopology J] in
theorem slice_continuous (s : J) (hG : Continuous G) :
    Continuous (fun y => G (s,y)) :=
  hG.comp (continuous_const.prodMk continuous_id)

include hG

theorem test_continuous (φ : Test 2 ℂ) :
    Continuous (fun s => ∫ y, φ y * G (s,y)) := by
  have hc : IsCompact ((univ : Set J) ×ˢ tsupport φ) :=
    isCompact_univ.prod φ.hasCompactSupport
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hG.continuousOn
  have hi := φ.continuous.integrable_of_hasCompactSupport (μ := volume) φ.hasCompactSupport
  refine continuous_of_dominated (F := fun s y => φ y * G (s,y))
    (fun s => (φ.continuous.mul (slice_continuous s hG)).aestronglyMeasurable)
    ?_ (hi.norm.mul_const B) ?_
  · intro s
    refine .of_forall fun y => ?_
    by_cases hy : y ∈ tsupport φ
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB (s,y) ⟨trivial,hy⟩) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · exact .of_forall fun y =>
      continuous_const.mul (hG.comp (continuous_id.prodMk continuous_const))

theorem closed (b : ℝ) (M : ℝ≥0∞) :
    IsClosed {s | size b (fun y => G (s,y)) ≤ M} := by
  by_cases hm : M = ⊤
  · simp [hm]
  have he : {s | size b (fun y => G (s,y)) ≤ M} =
      ⋂ φ : Test 2 ℂ, {s | ‖∫ y, φ y * G (s,y)‖ ≤ M.toReal * ‖testMap (-b) φ‖} := by
    ext s
    rw [Set.mem_setOf,mem_iInter]
    have hh := sublevel (slice_continuous s hG).locallyIntegrable
      (ENNReal.toReal_nonneg (a := M)) b
    rw [ENNReal.ofReal_toReal hm] at hh
    exact hh
  rw [he]
  exact isClosed_iInter fun φ => isClosed_le (test_continuous hG φ).norm continuous_const

theorem lower (b : ℝ) :
    LowerSemicontinuous (fun s => size b (fun y => G (s,y))) :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr (closed hG b)

theorem borel [MeasurableSpace J] [OpensMeasurableSpace J] (b : ℝ) :
    _root_.Measurable (fun s => size b (fun y => G (s,y))) :=
  (lower hG b).measurable

end Curvature.Initial.ForcedStrip.Measurable
