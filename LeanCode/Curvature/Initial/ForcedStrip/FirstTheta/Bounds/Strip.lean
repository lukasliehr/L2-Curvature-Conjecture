import Curvature.Initial.ForcedStrip.FirstTheta.Bounds.Hessian
import Curvature.Initial.ForcedStrip.FirstNormal.Bulk.Low
import Curvature.Initial.ForcedStrip.FirstNormal.Derivative.Trace

/-!
# Leaf Hessians in the bulk second norm

For `st:initial-angular:first-T`, the lapse is controlled by the
full first derivative of its projected gradient. Apply the scalar
order-two estimate to the lapse variation on the leaves of finite
size, which suffice for the strip norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times frame)
open Norms (timeMeasure leafH mixedH leafLp stripLp)
open VectorTrace (regular_dP)
open LapseMultipliers (size_continuous along_continuous frame_continuous)
open FirstNormal.Bulk (Estimate)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {φ : Ambient → ℝ} (hφ : Regular (F.S w) φ)

include H

theorem projection_continuous {U : Ambient → Ambient} (hu : ContinuousOn U (F.S w)) :
    ContinuousOn (fun x => F.projection g w x (U x)) (F.S w) := by
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth.continuousOn
  have hg := ((H.ambient.joint_form F).restrict w).smooth.continuousOn
  exact hu.sub (((hg.clm_apply hu).clm_apply hn).smul hn)

include hφ

theorem hessian_continuous : ContinuousOn (F.hessianLength g w φ) (F.S w) := by
  let L := Bounds.projected F g w φ
  have hc (i : Fin 3) : ContinuousOn (fun x => L x (frame (g x) i)) (F.S w) :=
    projection_continuous H (along_continuous H (regular_dP H hφ)
      (projection_continuous H (frame_continuous H i).continuousOn))
  refine (continuousOn_finsetSum Finset.univ fun i _ =>
    (size_continuous H (hc i)).pow 2).sqrt.congr ?_
  intro x hx
  change F.hessianLength g w φ x =
    Real.sqrt (∑ i, Continuity.length (g x) (L x (frame (g x) i)) ^ 2)
  rw [← Bounds.projected_sq H hφ hx,
    Real.sqrt_sq (show 0 ≤ F.hessianLength g w φ x from Real.sqrt_nonneg _)]

theorem hessian_leaf {s : ℝ} (hs : s ∈ times 2) :
    leafLp F g w s 2 (F.hessianLength g w φ) ≤ ENNReal.ofReal CL * leafH F w s 2 φ := by
  by_cases ht : leafH F w s 2 φ = ⊤
  · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le H.ambient.constant)).ne']
    exact le_top
  let f := fun x => (φ x : ℂ)
  have he := H.calculus.leaf.derivative.hessian w s hs f
    (Leaf.smooth_of_regular (hφ.post Complex.ofRealCLM.contDiff) s)
    (lt_top_iff_ne_top.mpr ht)
  refine le_trans (eLpNorm_mono fun y => ?_) he
  let x := F.X w (s,y)
  change ‖F.hessianLength g w φ x‖ ≤ ‖Leaf.hessianSize F g w f x‖
  rw [Real.norm_of_nonneg (show 0 ≤ F.hessianLength g w φ x from Real.sqrt_nonneg _),
    Real.norm_eq_abs]
  exact (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans (le_abs_self _)

theorem hessian_strip (hsmall : CL*ε ≤ 1/2) :
    Estimate F g w 2 (F.hessianLength g w φ)
      (2 * ENNReal.ofReal CL * mixedH F w 2 2 φ) := by
  refine ⟨hessian_continuous H hφ,VectorTrace.Bulk.strip_of_leaf H hsmall
    (hessian_continuous H hφ) ENNReal.ofReal_lt_top ?_⟩
  exact (ae_restrict_mem measurableSet_Icc).mono fun _ hs => hessian_leaf H hφ hs

omit hφ in
theorem hessian_a (hsmall : CL*ε ≤ 1/2) (w : Sphere) :
    Estimate F g w 2 (F.hessianLength g w (F.a g w)) (29 * ENNReal.ofReal (CL*ε)) := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  exact ⟨hessian_continuous H ha,(FirstNormal.Bulk.dp_two H hsmall w).compare
    (fun _ _ => Real.sqrt_nonneg _) (fun _ hx => Bounds.projected_le H ha hx)⟩

omit hφ in
theorem hessian_v (hsmall : CL*ε ≤ 1/2) (d : Direction w) :
    Estimate F g w 2 (F.hessianLength g w (F.v w g d))
      (2 * ENNReal.ofReal CL * mixedH F w 2 2 (F.v w g d)) :=
  hessian_strip H (H.inverse.regular_v H.ambient d) hsmall

end Curvature.Initial.ForcedStrip.FirstTheta
