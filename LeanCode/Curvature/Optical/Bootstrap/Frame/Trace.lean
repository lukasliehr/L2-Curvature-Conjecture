import Curvature.Optical.Bootstrap.Frame.Arrays
import Curvature.Optical.Bootstrap.Frame.Planar

/-!
# Weak curvature traces on the parallel frame

Use one planar constant, chosen solely from the comparison bound,
for the two energy sums, the Cartesian frame derivative and the
curvature flux in area measure.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff xt time slab)
open Sharp.Frame (Leaf SlabField Slab Smooth frameLength basis Basis₂ spatialField)
open Heat (Profiles)
open Heat.Parameter (Time)
open Sobolev (classicalGradient axis)
open Angular (Sphere Space)
open Planar (Geometry strip)
open ParallelFrame (boundCost)

variable {K₀ η s h t : ℝ} {p : Profiles} {C : Cutoff} {a b c d e : ℝ≥0∞}

theorem trace_sums (hk : 0 < K₀) (hη : 0 ≤ η)
    (ha : a ≤ ENNReal.ofReal (2*K₀*η)) (hb : b ≤ ENNReal.ofReal (2*K₀*η))
    (hc : c ≤ ENNReal.ofReal (2*K₀*η)) (hd : d ≤ ENNReal.ofReal (K₀*η))
    (he : e ≤ ENNReal.ofReal (√2*(K₀*η))) :
    a + b + c + d + e ≤ ENNReal.ofReal (traceCost K₀ * η) := by
  refine (add_le_add (add_le_add (add_le_add (add_le_add ha hb) hc) hd) he).trans ?_
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_
    (mul_le_mul_of_nonneg_right (show 10*K₀ ≤ traceCost K₀ from le_max_right _ _) hη))
  have hs : √2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hk.le hη),mul_nonneg hk.le hη]

theorem trace_pair (hk : 0 < K₀) (hη : 0 ≤ η)
    (ha : a ≤ ENNReal.ofReal (2*K₀*η)) (hb : b ≤ ENNReal.ofReal (2*K₀*η)) :
    a + b ≤ ENNReal.ofReal (traceCost K₀ * η) := by
  simpa only [add_zero] using trace_sums hk hη ha hb (c := 0) (d := 0) (e := 0)
    zero_le zero_le zero_le

namespace Selection

variable (A : Selection C p K₀ h η s)

theorem frame_mixed :
    xt s 2 ⊤ A.broad.frameSpatial ≤ ENNReal.ofReal (planarCost K₀ * η) :=
  le_trans (le_trans (le_trans le_add_self le_self_add) le_self_add) A.broad.bounds.derivatives

theorem derivative_trace (ht : t ∈ Icc 0 s) :
    eLpNorm (CutTrace.frameDerivative A.setting t) 2 volume ≤ ENNReal.ofReal (traceCost K₀) := by
  rw [show CutTrace.frameDerivative A.setting t = fun x => ‖A.broad.frameSpatial (t,x)‖ from
    funext (A.frameDerivative_eq ht),eLpNorm_norm]
  exact ((A.frame_slice ht).trans A.frame_mixed).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_of_le_one_right (zero_le_one.trans (one_le_planarCost _)) A.input.size.2).trans
      (planar_le_traceCost _)))

theorem initial_trace : CutTrace.gammaInitial A.setting ≤ ENNReal.ofReal (K₀*η) := by
  rw [A.rotation]
  exact le_add_self.trans A.bounds.cap.coordinate

theorem assumptions : CutTrace.Assumptions A.setting A.planar η := by
  have h₀ := zero_lt_one.trans_le A.input.one
  have hη := A.positive.le
  refine ⟨A.input.size,A.metric,fun _ _ => rfl,fun _ _ => rfl,A.coordinates,
    fun z hz => ?_,fun _ ht => A.derivative_trace ht,?_,?_⟩
  · exact (A.B.lapse _ (A.setting.mem hz).1).2.trans (one_le_traceCost K₀)
  · exact trace_pair h₀ hη
      (A.energy_bound A.setting.zeta_smooth A.bounds.zeta_fields)
      (A.energy_bound A.setting.kappaBar_smooth A.bounds.kappaBar_fields)
  · exact trace_sums h₀ hη
      (A.energy_bound (CutTrace.chi_smooth A.setting) A.bounds.chi_fields)
      (A.energy_bound (CutTrace.kP_smooth A.setting) A.bounds.kP_fields)
      (A.energy_bound (CutTrace.kappa_smooth A.setting) A.bounds.kappa_fields)
      A.initial_trace A.bounds.rho

theorem estimates : CutTrace.Conclusion A.setting (CutTrace.constant (traceCost K₀) * η) :=
  A.assumptions.estimate

theorem distributions : CutTrace.Distributions A.setting := A.assumptions.distributions

end Selection
end Curvature.Optical.Bootstrap
