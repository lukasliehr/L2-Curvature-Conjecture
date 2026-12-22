import Curvature.Initial.LapseRecovery.Vector
import Curvature.Initial.LapseRecovery.Intrinsic
import Curvature.Initial.PrefixTilt.Length

/-!
# Realizing the intrinsic quantities in the graph

The level data use the smooth chart extension on an open set. The
first and second derivatives below identify their contractions with
the closed graph definitions, also at the incoming and terminal leaves.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix frame length a Na gradA covVector projection
  gradLength tangentLength bulk leafSup)
open SpatialBounds (thetaSize vSharp vLength DqLength DvLength D2aLength)
open GraphExtension (plus U time)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {b c ε C : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {x : Ambient}

namespace Model
open PrefixTilt.Model (level fr ortho fr_apply lapse_eq normal_eq projection_eq gradient_eq
  da_eq second_eq hess_eq)
open LocalLevels.Data.NormalDerivatives (da q_le v_sq g_sq)
variable (h : GraphExtension.Chart g k b c (plus f))
    (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))

local notation "I" => 𝓘(ℝ,Ambient)
local notation "gM" => Local.ambient g
local notation "uM" => time c (plus f)
local notation "aM" => LocalLevels.lapse gM uM
local notation "NM" => LocalLevels.normal gM uM
local notation "qM" => LocalLevels.q gM uM
local notation "vM" => LocalLevels.dP gM uM aM
local notation "πM" => LocalLevels.proj gM uM
local notation "p" => Φ f w

include h

theorem q_eq (hx : x ∈ U c (plus f)) :
    qM x = GraphExtension.Na c g (plus f) x := by
  have ha : aM =ᶠ[𝓝 x] GraphExtension.lapse c g (plus f) :=
    (h.open_U.eventually_mem hx).mono fun _ hy => lapse_eq h hy
  change mvfderiv I aM x (NM x) = _
  rw [mvfderiv,mfderiv_eq_fderiv,ha.fderiv_eq,normal_eq h hx]
  rfl

theorem vector (hx : x ∈ U c (plus f)) :
    vM x = LapseRecovery.vector c g (plus f) x := by
  rw [LocalLevels.dP,LocalLevels.proj_apply,(level h).metric.symm x (NM x),
    (level h).metric.gradient_pairing]
  change gradient I gM aM x - qM x • NM x = _
  rw [q_eq h hx,normal_eq h hx,gradient_eq h hx]
  rfl

theorem derivative (hx : x ∈ U c (plus f)) (X Y : Ambient) :
    (level h).covV x X Y =
      form (g x) (Continuity.derivative g (LapseRecovery.vector c g (plus f)) x X) Y := by
  have hd := (((level h).smooth_dP (level h).smooth_lapse).contMDiffAt
    (h.open_U.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [LocalLevels.Data.covV,PrefixTilt.Model.vector_eq h hx hd (fun _ hy => vector h hy)]
  rfl

include he

theorem v_eq (hw : w ∈ box b) : vM p = vSharp P.cap g f dt w :=
  (vector h (h.maps_original hw)).trans (LapseRecovery.vector_eq h P he hw).symm

theorem q_at (hw : w ∈ box b) : qM p = Na P.cap g f dt w :=
  (q_eq h (h.maps_original hw)).trans (h.Na_at P he hw)

theorem v_square (hw : w ∈ box b) :
    vLength P.cap g f dt w ^ 2 = gradLength P.cap g f dt w ^ 2 - Na P.cap g f dt w ^ 2 := by
  rw [vLength,PrefixTilt.Model.length_sq h,← v_eq h P he hw,← da_eq h P he hw,← q_at h P he hw]
  change gM p (vM p) (vM p) = _
  rw [LocalLevels.dP,LocalLevels.Data.NormalDerivatives.proj_sq (level h) (h.maps_original hw),
    (level h).metric.symm p (NM p),(level h).metric.gradient_pairing aM p (NM p),
    LocalLevels.Data.NormalDerivatives.a_sq (ortho h p)]
  rfl

theorem gradient_q (hw : w ∈ box b) :
    gradient I gM qM p = Continuity.scalarGrad P.cap g f dt (Na P.cap g f dt) w := by
  apply (level h).metric.nondegenerate p
  ext X
  have hq : qM =ᶠ[𝓝 p] GraphExtension.Na c g (plus f) :=
    (h.open_U.eventually_mem (h.maps_original hw)).mono fun _ hy => q_eq h hy
  rw [(level h).metric.gradient_pairing,mvfderiv,mfderiv_eq_fderiv,hq.fderiv_eq]
  let Z := GraphExtension.Na c g (plus f)
  have heq : Continuity.scalarGrad P.cap g f dt (Na P.cap g f dt) w =
      euclideanOperator (g p)⁻¹ (classicalGradient Z p) :=
    congrArg (euclideanOperator (g p)⁻¹) (PiLp.ext fun i => derivative_q h P he hw (axis i))
  rw [heq]
  change fderiv ℝ Z p X = form (g p) (euclideanOperator (g p)⁻¹ (classicalGradient Z p)) X
  rw [RicciCoordinates.form_symm (h.prepared.metric_symm p),Parabolic.Graph.form_inner,
    ← euclideanOperator_mul,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (h.prepared.positive p).det_pos.ne'),euclideanOperator_one,
    real_inner_comm]
  change fderiv ℝ Z p (X : Ambient) = ⟪classicalGradient Z p,(X : Ambient)⟫
  rw [← Sobolev.sum_coord_axis (X : Ambient)]
  simp only [map_sum,map_smul,smul_eq_mul,inner_sum,real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => by
    simp [classicalGradient,axis,EuclideanSpace.inner_single_right]

theorem dq_eq (hw : w ∈ box b) :
    Intrinsic.dq gM uM p (fr h p) = DqLength P.cap g f dt w := by
  rw [Intrinsic.dq,← Real.sqrt_sq (LocalLevels.Data.NormalDerivatives.nonneg _),
    LocalLevels.Data.NormalDerivatives.square]
  simp_rw [← (level h).dP_pair (h.maps_original hw),← g_sq (ortho h p)]
  rw [LocalLevels.dP,gradient_q h P he hw,projection_eq h (h.maps_original hw),h.projection_at hw]
  rfl

theorem dv_at (hw : w ∈ box b) (X Y : Ambient) :
    (level h).covV p X Y = SpatialBounds.Dv P.cap g f dt w X Y := by
  rw [derivative h (h.maps_original hw),SpatialBounds.Dv,cov_vector_eq h P he hw]

theorem dv_eq (hw : w ∈ box b) :
    Intrinsic.dv (level h) p (fr h p) = DvLength P.cap g f dt w := by
  rw [Intrinsic.dv,← Real.sqrt_sq (LocalLevels.Data.NormalDerivatives.nonneg _),
    LocalLevels.Data.NormalDerivatives.square,Fintype.sum_prod_type]
  simp only [dv_at h P he hw,fr_apply]
  rfl

theorem d2a_eq (hw : w ∈ box b) :
    Intrinsic.d2a (level h) p (fr h p) = D2aLength P.cap g f dt w := by
  rw [Intrinsic.d2a,← Real.sqrt_sq (LocalLevels.Data.NormalDerivatives.nonneg _),
    LocalLevels.Data.NormalDerivatives.square,Fintype.sum_prod_type]
  simp only [dv_at h P he hw,projection_eq h (h.maps_original hw),fr_apply,h.projection_at hw]
  rfl

end Model
end Curvature.Initial.LapseRecovery
