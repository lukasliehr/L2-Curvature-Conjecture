import Curvature.Initial.ForcedStrip.LapseMultipliers.Split

/-!
# Continuity of the geometric factors

For `st:initial-angular:lapse-multipliers`, the ambient frame varies
smoothly. Recover continuity of the tangential size from the squared
splitting, without differentiating the leaf frame.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.LapseMultipliers
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat coord)
open Continuity (length frame invRoot)
open Sobolev (axis)
open Low (vectorSize)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (h : Datum T CL ε g k F) {V : Ambient → Ambient}

include h

theorem size_continuous (hv : ContinuousOn V (F.S w)) :
    ContinuousOn (vectorSize g V) (F.S w) :=
  (((((h.ambient.joint_form F).restrict w).smooth.continuousOn).clm_apply hv).clm_apply hv).sqrt

theorem frame_continuous (i : Fin 3) : Continuous (fun x => frame (g x) i) := by
  have hr : ContDiff ℝ ∞ (fun x => invRoot (g x)) := contDiffOn_univ.mp
    (Alignment.MatrixRoots.field_smooth h.ambient.data.metric.contDiffOn
      (fun x _ => h.ambient.data.positive x)).2
  apply ContDiff.continuous (𝕜 := ℝ) (n := ∞)
  apply (contDiff_piLp 2).mpr
  intro j
  change ContDiff ℝ ∞ (fun x => ∑ l, invRoot (g x) j l * axis i l)
  exact ContDiff.sum fun l _ =>
    ((coord j l).contDiff.comp hr).mul contDiff_const

theorem along_continuous (hv : Regular (F.S w) V)
    {Y : Ambient → Ambient} (hy : ContinuousOn Y (F.S w)) :
    ContinuousOn (fun x => F.vectorD g w V x (Y x)) (F.S w) :=
  ((hv.differential (F.unique w)).smooth.continuousOn.clm_apply hy).add
    (((((h.ambient.joint_connection F).restrict w).smooth.continuousOn).clm_apply hy).clm_apply
      hv.smooth.continuousOn)

theorem normal_continuous (hv : Regular (F.S w) V) :
    ContinuousOn (vectorSize g (F.vectorN g w V)) (F.S w) :=
  size_continuous h (along_continuous h hv
    ((h.inverse.joint_N h.ambient).restrict w).smooth.continuousOn)

theorem full_continuous (hv : Regular (F.S w) V) :
    ContinuousOn (F.vectorDLength g w V) (F.S w) :=
  (continuousOn_finsetSum _ fun i _ =>
    (size_continuous h (along_continuous h hv (frame_continuous h i).continuousOn)).pow 2).sqrt

theorem tangent_continuous (hv : Regular (F.S w) V) :
    ContinuousOn (F.vectorPLength g w V) (F.S w) := by
  refine (((full_continuous h hv).pow 2).sub ((normal_continuous h hv).pow 2)).sqrt.congr ?_
  intro x hx
  simp only [Pi.sub_apply,Pi.pow_apply]
  rw [derivative_sq h hx,vectorSize,add_sub_cancel_right,
    Real.sqrt_sq (show 0 ≤ F.vectorPLength g w V x from Real.sqrt_nonneg _)]

theorem dPq_continuous : ContinuousOn (vectorSize g (F.dP g w (F.q g w))) (F.S w) := by
  have hg := (h.ambient.joint_inverse F).apply (h.inverse.joint_q h.ambient).differential
  have hn := h.inverse.joint_N h.ambient
  exact size_continuous h ((hg.sub
    ((((h.ambient.joint_form F).apply hg).apply hn).smul hn)).restrict w).smooth.continuousOn

end Curvature.Initial.ForcedStrip.LapseMultipliers
