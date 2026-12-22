import Curvature.Measure.Coarea.Regular.Basic
import Curvature.Measure.Coarea.Temporal.Complex

/-!
# Weighted level measures on the ambient space

Theorem 30.14 (`sc:coarea:regular-level`). Weight the induced area
by the positive lapse before applying the inclusion. Consequently
no measurability of the chosen representative of the phase outside
the open set is needed.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Coarea

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace RegularLevel

variable {g : BilinearField 𝓘(ℝ,E) M} {U : Set M} {u : M → ℝ}
    (h : RegularLevel g U u)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

def slice (s : ℝ) : Measure M :=
  ((h.area s).withDensity (fun p => ENNReal.ofReal (h.lapse p.val))).map Subtype.val

omit [SecondCountableTopology M] in
theorem measurable_lapse (s : ℝ) :
    Measurable (fun p : level U u s => h.lapse p.val) :=
  (h.smooth_lapse.continuousOn.comp_continuous continuous_subtype_val
    (fun p => p.property.1)).measurable

theorem lintegral_slice (s : ℝ) {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂h.slice s) =
      ∫⁻ p : level U u s, f p.val * ENNReal.ofReal (h.lapse p.val) ∂h.area s := by
  rw [slice,lintegral_map hf measurable_subtype_coe,
    lintegral_withDensity_eq_lintegral_mul _ (h.measurable_lapse s).ennreal_ofReal
      (show Measurable (fun p : level U u s => f p.val) from hf.comp measurable_subtype_coe)]
  exact lintegral_congr fun _ => mul_comm _ _

theorem integral_slice (s : ℝ) {f : M → ℂ} (hf : Measurable f) :
    (∫ p, f p ∂h.slice s) =
      ∫ p : level U u s, h.lapse p.val • f p.val ∂h.area s := by
  rw [slice,integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (h.measurable_lapse s).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun p => congrArg (· • f p.val)
    (ENNReal.toReal_ofReal (h.lapse_pos p.property.1).le))

theorem slice_empty (s : ℝ) [IsEmpty (level U u s)] : h.slice s = 0 := by
  rw [slice,h.area_empty]
  simp

theorem restrict_slice (s : ℝ) : (h.slice s).restrict U = h.slice s := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change h.slice s Uᶜ = 0
  rw [slice,Measure.map_apply measurable_subtype_coe h.open_set.measurableSet.compl]
  have he : (Subtype.val : level U u s → M) ⁻¹' Uᶜ = ∅ :=
    eq_empty_of_forall_notMem fun p hp => hp p.property.1
  rw [he,measure_empty]

end RegularLevel
end Curvature.Coarea
