import Curvature.Initial.HorizontalCalculus.Chart
import Curvature.Initial.HorizontalDerivatives.Basic
import Curvature.Initial.MeasurableScale.Basic

/-!
# Time derivative of the angular chart pullback

Part (P2) in `st:fd062-2:products`. Resolve the graph velocity
into the normal velocity and the lift of its two horizontal
drift components. The formula uses within derivatives on both caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip (Regular)
open HorizontalDerivatives (push_foot pull_diff pull_smooth)
open ForcedStrip.Leaf (smooth_of_regular)

namespace Time
variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s)
variable {φ : Ambient → ℝ} (hφ : Regular (F.S w) φ)

include h

theorem drift_tangent (y : Plane) :
    F.du w (F.X w (s,y)) (F.drift g w (F.X w (s,y))) = 0 := by
  let z := (s,y)
  let x := F.X w z
  have hz : z ∈ box 2 := ⟨h.time,trivial⟩
  have hx : x ∈ F.S w := F.mem w hz
  have hd := (h.smooth_u.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hm : MapsTo (fun t => F.X w (t,y)) (times 2) (F.S w) :=
    fun t ht => F.mem w ⟨ht,trivial⟩
  have he := hd.comp_hasDerivWithinAt s (F.time_derivative w hz) hm
  have hh : HasDerivWithinAt (fun t : ℝ => t) (F.du w x (F.dt w z • w.val)) (times 2) s :=
    he.congr (fun t ht => (F.u_X w (z := (t,y)) ⟨ht,trivial⟩).symm) (F.u_X w hz).symm
  have hd' := (uniqueDiffOn_Icc (by norm_num : (-2:ℝ) < 2) _ h.time).eq_deriv _
    hh ((hasDerivAt_id' s).hasDerivWithinAt)
  have hg : F.gradient g w x ≠ 0 := by
    intro h₀
    exact h.regular x hx (by rw [← ForcedStrip.S2.form_gradient h.metric,h₀,map_zero])
  have hp := Parabolic.Graph.form_positive (h.metric x) hg
  have ha : F.a g w x * F.du w x (F.N g w x) = 1 := by
    rw [Phase.N,map_smul,smul_eq_mul,← ForcedStrip.S2.form_gradient h.metric,
      Phase.a,← mul_assoc,← sq,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  change F.du w x (F.drift g w x) = _
  rw [Phase.drift,show F.labels w x = z from F.labels_X w hz,map_sub,hd',map_smul,
    smul_eq_mul,ha,sub_self]

include hφ in
theorem identity (y : Plane) :
    F.timePartial w φ s y = F.a g w (F.X w (s,y)) * F.nScalar g w φ (F.X w (s,y)) +
      ∑ i, F.foot w (F.drift g w (F.X w (s,y))) i *
        fderiv ℝ (F.pullScalar w φ s) y (axis i) := by
  let z := (s,y)
  let x := F.X w z
  let V := F.drift g w x
  let D := fderivWithin ℝ φ (F.S w) x
  have hz : z ∈ box 2 := ⟨h.time,trivial⟩
  have hx : x ∈ F.P w s := ⟨F.mem w hz,F.u_X w hz⟩
  have ha := ((HorizontalDerivatives.smooth_within (smooth_of_regular hφ s) hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hm : MapsTo (fun t => F.X w (t,y)) (times 2) (F.S w) :=
    fun t ht => F.mem w ⟨ht,trivial⟩
  have hv : F.dt w z • w.val = F.a g w x • F.N g w x + V := by
    unfold V
    rw [Phase.drift,show F.labels w x = z from F.labels_X w hz,add_comm,sub_add_cancel]
  have ht := F.time_derivative w hz
  rw [hv] at ht
  have hs := (ha.comp_hasDerivWithinAt s ht hm).derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-2:ℝ) < 2) s h.time)
  rw [Phase.timePartial,show derivWithin (fun t => F.pullScalar w φ t y) (times 2) s = _
    from hs,F.nScalar_eq h.metric,map_add,map_smul,smul_eq_mul]
  congr 1
  change D V = ∑ i, F.foot w V i * fderiv ℝ (F.pullScalar w φ s) y (axis i)
  have he := pull_diff h.time (smooth_of_regular hφ s) y (F.foot w V)
  rw [push_foot h y V (drift_tangent h y)] at he
  rw [← show fderiv ℝ (F.pullScalar w φ s) y (F.foot w V) = D V from he]
  exact (congrArg (fderiv ℝ (F.pullScalar w φ s) y) (Sobolev.sum_coord_axis (F.foot w V))).symm.trans
    (by rw [map_sum]; simp only [map_smul,smul_eq_mul])

end Time

end Curvature.Initial.HorizontalCalculus
