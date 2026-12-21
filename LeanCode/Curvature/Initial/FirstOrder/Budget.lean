import Curvature.Initial.FirstOrder.Scalar
import Curvature.Initial.FirstOrder.Metric.Global

/-!
# First derivative bounds for Cartesian components

For `st:fd067-1:graph-first-order`, use Hölder at 4 and 4 for
the product of the metric derivative and the tensor length.
The same nonnegative upper bound works on the strip, after
pullback to the product, and on the interior in Cartesian volume.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FirstOrder
open Parabolic.Graph (Field Plane Ambient Label Φ)
open Continuity (times box region dV area)
open SpatialBounds (partialLength)

def majorant (g : Field) (u v : Ambient → ℝ) := v + partialLength g • u
def lowerCost (C : ℝ) : ℝ≥0∞ := 1 + 8 * ENNReal.ofReal (Metric.metricCost C) * 2048
def componentCost (C K : ℝ) : ℝ≥0∞ := 8 * ENNReal.ofReal K * lowerCost C

theorem componentCost_finite (C K : ℝ) : componentCost C K < ⊤ := by
  unfold componentCost lowerCost
  finiteness

variable {ι : Type*} [Fintype ι] {b C K : ℝ} {g : Field} {f dt : Label → ℝ}
    {T : ι → Ambient → ℝ} {u v : Ambient → ℝ}
    (h : GraphMeasures.Data b g f dt) (c : Components b g f T u v K)
    (hG : eLpNorm (partialLength g) 4 volume ≤ ENNReal.ofReal (Metric.metricCost C))

include h in
theorem partial_continuous : Continuous (partialLength g) := by
  rw [← funext (Metric.G_norm g)]
  exact (Metric.G_smooth h.metric).continuous.norm

include h c

theorem majorant_continuous : ContinuousOn (majorant g u v) (region b f) :=
  c.derivative.add ((partial_continuous h).continuousOn.smul c.length)

omit h in
theorem majorant_nonneg {x : Ambient} (hx : x ∈ region b f) : 0 ≤ majorant g u v x :=
  add_nonneg (c.derivative_nonneg x hx)
    (mul_nonneg (Real.sqrt_nonneg _) (c.nonneg x hx))

set_option maxHeartbeats 450000
include hG

theorem majorant_bound :
    eLpNorm (majorant g u v) 2 (stripVolume b g f) ≤ lowerCost C * energy b g f u v := by
  let μ := stripVolume b g f
  have hv : AEStronglyMeasurable v μ :=
    c.derivative.aestronglyMeasurable h.closed_region.measurableSet
  have hu : AEStronglyMeasurable u μ :=
    c.length.aestronglyMeasurable h.closed_region.measurableSet
  have hg : AEStronglyMeasurable (partialLength g) μ :=
    (partial_continuous h).aestronglyMeasurable
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hh : eLpNorm (partialLength g • u) 2 μ ≤
      8 * ENNReal.ofReal (Metric.metricCost C) * (2048 * energy b g f u v) :=
    (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hu hg).trans
      (mul_le_mul' ((ambient_upper h (by norm_num) _).trans (mul_le_mul_right hG _)) (four h c))
  rw [lowerCost,add_mul,one_mul,mul_assoc _ 2048]
  exact (eLpNorm_add_le hv (hg.smul hu) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (add_le_add le_add_self hh)

omit [Fintype ι] c hG in
private theorem component_le (r : Ambient → ℝ) (hr : ContinuousOn r (region b f))
    (hsmall : eLpNorm r 2 (stripVolume b g f) ≤ lowerCost C * energy b g f u v)
    {E : Type*} [NormedAddCommGroup E] (A : Ambient → E)
    (ha : ∀ x ∈ interior (region b f), ‖A x‖ ≤ K * ‖r x‖) :
    eLpNorm (A ∘ Φ f) 2 (product b) ≤ componentCost C K * energy b g f u v ∧
    eLpNorm A 2 (volume.restrict (interior (region b f))) ≤
      componentCost C K * energy b g f u v := by
  have h₁ : ∀ᵐ w ∂product b, ‖(A ∘ Φ f) w‖ ≤ K * ‖(r ∘ Φ f) w‖ := by
    rw [product_interior]
    exact (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hw => ha _ (maps_interior h hw)
  have h₂ : ∀ᵐ x ∂volume.restrict (interior (region b f)), ‖A x‖ ≤ K * ‖r x‖ :=
    (ae_restrict_mem isOpen_interior.measurableSet).mono ha
  have h3 := (product_lower h hr (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (mul_le_mul_right hsmall _)
  have h4 := (ambient_lower h (by norm_num : (1:ℝ≥0∞) ≤ 2) r).trans
    (mul_le_mul_right hsmall _)
  have he : ENNReal.ofReal K * (8 * (lowerCost C * energy b g f u v)) =
      componentCost C K * energy b g f u v := by unfold componentCost; ac_rfl
  exact ⟨(eLpNorm_le_mul_eLpNorm_of_ae_le_mul h₁ _).trans
    ((mul_le_mul_right h3 _).trans_eq he),
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h₂ _).trans ((mul_le_mul_right h4 _).trans_eq he)⟩

omit hG in
theorem values (i : ι) :
    eLpNorm (T i ∘ Φ f) 2 (product b) ≤ componentCost C K * energy b g f u v ∧
    eLpNorm (T i) 2 (volume.restrict (interior (region b f))) ≤
      componentCost C K * energy b g f u v := by
  refine component_le h u c.length
    (le_self_add.trans (le_mul_of_one_le_left zero_le (show 1 ≤ lowerCost C from le_self_add)))
    (T i) fun x hx => ?_
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (c.nonneg x (interior_subset hx))]
  exact c.upper i x (interior_subset hx)

theorem derivatives (i : ι) :
    eLpNorm (fderiv ℝ (T i) ∘ Φ f) 2 (product b) ≤ componentCost C K * energy b g f u v ∧
    eLpNorm (fderiv ℝ (T i)) 2 (volume.restrict (interior (region b f))) ≤
      componentCost C K * energy b g f u v := by
  refine component_le h (majorant g u v) (majorant_continuous h c)
    (majorant_bound h c hG) (fderiv ℝ (T i)) fun x hx => ?_
  rw [Real.norm_of_nonneg (majorant_nonneg c (interior_subset hx))]
  exact c.partial_bound i x hx

theorem derivative_product (i : ι) :
    eLpNorm (ProductTrace.diff (T i ∘ Φ f)) 2 (product b) ≤
      8 * (componentCost C K * energy b g f u v) :=
  (product_derivative h (c.smooth i)).trans (mul_le_mul_right (derivatives h c hG i).1 _)

end Curvature.Initial.FirstOrder
