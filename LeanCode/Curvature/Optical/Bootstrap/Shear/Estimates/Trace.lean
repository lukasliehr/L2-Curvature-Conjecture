import Curvature.Optical.Bootstrap.Shear.Rows.Lists
import Curvature.Optical.Bootstrap.Resolvent.Products.Linear

/-!
# The known trace error on the full tensor list

For `st:fd112-2:shear`, insert the metric in the two old tensor slots
of the product of the expansion with the spatial lapse derivative.
Use a Borel representative of this error on the product space.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Shear

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Sobolev (Gradient)
open Heat (Profiles)
open Resolvent (mixed mixed_congr mixed_map)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

theorem trace_measurable : AEStronglyMeasurable (insertTrace ∘ tauDn A) (slab s) := by
  rw [Sharp.slab_closed]
  exact (insertTrace.continuous.comp_continuousOn (tauDn_smooth A).continuousOn).aestronglyMeasurable
    (measurableSet_Icc.prod MeasurableSet.univ)

def traceError : PlaneEvent → Gradient 2 (ListSpace 2) :=
  (trace_measurable A).mk _

theorem traceError_borel : StronglyMeasurable (traceError A) :=
  (trace_measurable A).stronglyMeasurable_mk

theorem traceError_ae : traceError A =ᵐ[slab s] insertTrace ∘ tauDn A :=
  (trace_measurable A).ae_eq_mk.symm

theorem traceError_mixed :
    mixed C s (traceError A) ≤ ENNReal.ofReal ‖insertTrace‖ * mixed C s (tauDn A) := by
  rw [mixed_congr C (traceError_ae A)]
  exact mixed_map C s _ _

def dataCost (R K B E : ℝ) := R*K + (R*(K+K+B) + E)

/-- The quadratic terms are reduced to linear ones only at assembly. -/
theorem data_bound {R K B E η : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hη : η ∈ Icc (0:ℝ) 1) {u v z f a e : ℝ≥0∞}
    (hu : u ≤ ENNReal.ofReal R * z) (hv : v ≤ ENNReal.ofReal R * (z + f + a))
    (hz : z ≤ ENNReal.ofReal (K*η)) (hf : f ≤ ENNReal.ofReal (K*η))
    (ha : a ≤ ENNReal.ofReal (B*η^2)) (he : e ≤ ENNReal.ofReal (E*η^2)) :
    u + (v + e) ≤ ENNReal.ofReal (dataCost R K B E * η) := by
  have hn := hη.1
  have ht := pow_le_of_le_one hn hη.2 (by decide : (2:ℕ) ≠ 0)
  have ha' := ha.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht hB))
  have he' := he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht hE))
  refine (add_le_add (hu.trans (mul_le_mul_right hz _)) (add_le_add
    (hv.trans (mul_le_mul_right (add_le_add (add_le_add hz hf) ha') _)) he')).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ K*η) (by positivity : 0 ≤ K*η),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hR,
    ← ENNReal.ofReal_mul hR,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by unfold dataCost; ring)

end Curvature.Optical.Bootstrap.Shear
