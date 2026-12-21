import Curvature.Graph.SmoothMap.Differentiation
import Curvature.Graph.SmoothMap.Error

/-!
# Smooth lower-order term

The lower term itself need not have the same weighted majorant as
its time derivative. Obtain its membership from its zero value at
the initial jet and then identify its derivative by a segment estimate.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Spaces (Patch)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000

variable {P : Patch} {β C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set Jet} {R : ℝ}
namespace Coefficients
variable {K : ℕ → ℝ} {a : X → Jet → Hess →L[ℝ] ℝ} {b : X → Jet → ℝ}
    (c : Coefficients P β V K a b) {j : Input P β E C} (hj : Admissible j U V R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

def lowerOperator (c : Coefficients P β V K a b) (hj : Admissible j U V R) (z : E) :=
  (c.timeRow hj.openV j).substitute hj z + (c.slopeRow hj.openV j).substitute hj z

theorem lowerOperator_ae {z : E} (hz : z ∈ U) (h : E) :
    repr (c.lowerOperator hj z h) =ᵐ[P.μ]
      fun x => fderiv ℝ (b x) (j.e z x) (j.e h x) := by
  refine (repr_add _ _).trans ?_
  filter_upwards [(c.timeRow hj.openV j).substitute_ae hj hz h,
    (c.slopeRow hj.openV j).substitute_ae hj hz h] with x ht hp
  erw [Pi.add_apply,ht,hp]
  exact (jet_split _ _).symm

theorem lowerOperator_smooth : ContDiffOn ℝ ∞ (c.lowerOperator hj) U :=
  ((c.timeRow hj.openV j).smooth_substitution hj).add
    ((c.slopeRow hj.openV j).smooth_substitution hj)

theorem lowerOperator_bound {z : E} (hz : z ∈ U) :
    ‖c.lowerOperator hj z‖ ≤ K 1 * C + K 1 * C :=
  (norm_add_le _ _).trans (add_le_add
    ((c.timeRow hj.openV j).substitute_bound hj hz)
    ((c.slopeRow hj.openV j).substitute_bound hj hz))

theorem lowerOperator_lipschitz {z w : E} (hz : z ∈ U) (hw : w ∈ U) :
    ‖c.lowerOperator hj z - c.lowerOperator hj w‖ ≤
      (C * (K 2*C) + C * (K 2*C)) * ‖z-w‖ := by
  rw [lowerOperator,lowerOperator,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((c.timeRow hj.openV j).substitute_lipschitz hj hz hw)
    ((c.slopeRow hj.openV j).substitute_lipschitz hj hz hw))

include c hj in
theorem lower_mem {z : E} (hz : z ∈ U) : P.Mem β 2 (fun x => b x (j.e z x)) := by
  obtain ⟨m,hm,hh⟩ := c.lower_majorant hj z hz
  have hc : ContinuousOn (fun x => b x (j.e z x)) P.D :=
    c.lower.continuousOn.comp (continuousOn_id.prodMk (j.e_cont z))
      fun x hx => ⟨hx,hj.permitted z hz x hx⟩
  exact (dominated (hc.aestronglyMeasurable P.D.isOpen.measurableSet)
    hm ((ae_restrict_mem P.D.isOpen.measurableSet).mono hh)).1

def lowerValue (c : Coefficients P β V K a b) (hj : Admissible j U V R)
    (z : E) : P.Arrays β ℝ := by
  classical
  exact if hz : z ∈ U then Patch.ofMem (c.lower_mem hj hz) else 0

theorem lowerValue_ae {z : E} (hz : z ∈ U) :
    repr (c.lowerValue hj z) =ᵐ[P.μ] fun x => b x (j.e z x) := by
  rw [lowerValue,dif_pos hz]
  exact Patch.ofMem_ae _

theorem lowerValue_zero : c.lowerValue hj 0 = 0 := by
  apply represented_unique
  refine (c.lowerValue_ae hj hj.zero).trans
    (EventuallyEq.trans ?_ (repr_zero P β ℝ).symm)
  filter_upwards [ae_restrict_mem P.D.isOpen.measurableSet] with x hx
  rw [j.e_zero hx,c.zero _ hx]
  rfl

theorem lowerValue_derivative {z : E} (hz : z ∈ U) :
    HasFDerivAt (c.lowerValue hj) (c.lowerOperator hj z) z := by
  refine quadratic_derivative (M := C * (K 2*C + K 2*C)) ?_
  have h : Tendsto (fun h => z + h) (𝓝 (0:E)) (𝓝 z) := by
    simpa using! (continuous_const.add continuous_id : Continuous (fun h => z + h)).tendsto 0
  filter_upwards [h.eventually (hj.openU.mem_nhds hz)] with k hk
  obtain ⟨m,hm,hsize,he⟩ := c.lower_error hj hz hk
  have hc := j.nonneg
  have hb := zero_le_one.trans (c.one 2)
  rw [show C * (K 2*C + K 2*C) * ‖k‖ ^ 2 = C * ‖k‖ * ((K 2*C + K 2*C) * ‖k‖) by ring]
  refine dominated_norm _ hm hsize ?_ (by positivity) (by positivity)
  filter_upwards [ae_restrict_mem P.D.isOpen.measurableSet,
    repr_sub (c.lowerValue hj (z+k) - c.lowerValue hj z) (c.lowerOperator hj z k),
    repr_sub (c.lowerValue hj (z+k)) (c.lowerValue hj z),
    c.lowerValue_ae hj hk,c.lowerValue_ae hj hz,c.lowerOperator_ae hj hz k]
    with x hx h1 h2 h3 h4 h5
  simp only [h1,h2,h3,h4,h5,Pi.sub_apply]
  exact he x hx

theorem lowerValue_smooth : ContDiffOn ℝ ∞ (c.lowerValue hj) U := by
  rw [contDiffOn_infty_iff_fderiv_of_isOpen hj.openU]
  exact ⟨fun _ hz => (c.lowerValue_derivative hj hz).differentiableAt.differentiableWithinAt,
    (c.lowerOperator_smooth hj).congr fun _ hz => (c.lowerValue_derivative hj hz).fderiv⟩

end Coefficients
end Curvature.Graph.SmoothMap
