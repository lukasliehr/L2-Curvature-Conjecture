import Curvature.Initial.ShellAngular.Chain
import Curvature.Initial.Cap.Outer.Calculus

/-!
# The angular hypotheses in the radial extension

The extension has zero radial derivative. Thus its ambient
angular Hessian on two tangent vectors is the round Hessian.
An unrestricted second parameter derivative of the direction
contributes through its orthogonal projection.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellAngular
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope strip horizontal vertical)
open Parabolic.Continuation (remainder)
open Parabolic.Interior (Event)
open OverlapCylinder (ℓ)
open Extension.Classical (Matrix3)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open ForcedStrip (Phase)
open SelectedAngular (Seed pointSize hessian mixed secondSize mixedSize)
open CutoffData (R)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open Coercivity (radial radial_unit)
open SelectedRound (extension)
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

variable {V : Seed} {m : ℝ} {w : Sphere} {x : Ambient}

structure Pointwise (V : Seed) (x : Ambient) (w : Sphere) (m : ℝ) : Prop where
  smooth : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ V (x,w)
  nonneg : 0 ≤ m
  dx : ‖Optical.Dx V w x‖ ≤ m
  angular : ‖Optical.angular V w x‖ ≤ m
  second : ∀ a b : planeAt w, |hessian V w x a b| ≤ m * ‖a‖ * ‖b‖
  mixed : ∀ v : Ambient, ∀ b : planeAt w, |SelectedAngular.mixed V w x v b| ≤ m * ‖v‖ * ‖b‖

private theorem estimate_pair {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] G →L[ℝ] ℝ)
    (h : ∀ v : E, ∀ e : G, ‖v‖ = 1 → ‖e‖ = 1 → ‖B v e‖ₑ ≤ ENNReal.ofReal m)
    (hm : 0 ≤ m) (v : E) (e : G) : |B v e| ≤ m * ‖v‖ * ‖e‖ := by
  have hh : ‖B‖ ≤ m := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hm fun v hv =>
      ContinuousLinearMap.opNorm_le_of_unit_norm hm fun e he => ?_
    have ht := h v e hv he
    rwa [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff hm] at ht
  exact ((B v).le_opNorm e).trans
    (mul_le_mul_of_nonneg_right (B.le_of_opNorm_le hh v) (norm_nonneg _))

theorem Bounds.pointwise {F : Phase} {M η : ℝ} (h : Bounds F w M η)
    (hF : ForcedStrip.S2 F) (hx : x ∈ F.inside w) (hm : 0 ≤ M * η) :
    Pointwise (R F) x w (M * η) := by
  have h₀ := h x hx
  have h₁ := le_self_add.trans h₀
  have h₂ := le_self_add.trans h₁
  refine ⟨(hF.smooth_joint.contMDiffAt
    (hF.open_interior.mem_nhds (show (x,w) ∈ F.interiorSet from hx))).sub
      (Inversion.flat_smooth_phase (x,w)),hm,?_,?_,?_,?_⟩
  · have hh := le_self_add.trans h₂
    rwa [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff hm] at hh
  · have hh := le_add_self.trans h₂
    rwa [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff hm] at hh
  · refine estimate_pair (SelectedRound.form (R F) w x) (fun v e hv he => ?_) hm
    rw [SelectedRound.form_apply]
    refine le_trans ?_ (le_add_self.trans h₁)
    exact le_iSup₂_of_le v hv (le_iSup₂_of_le e he le_rfl)
  refine estimate_pair (mixed (R F) w x) (fun v e hv he => ?_) hm
  refine le_trans ?_ (le_add_self.trans h₀)
  exact le_iSup₂_of_le v hv (le_iSup₂_of_le e he le_rfl)

namespace Pointwise
variable (h : Pointwise V x w m)
include h

theorem extended : ContDiffAt ℝ ∞ (extension V) (x,w.val) :=
  SelectedRound.smooth_extension h.smooth

theorem DX (v : Ambient) :
    fderiv ℝ (extension V) (x,w.val) (v,0) = Optical.Dx V w x v := by
  have hd := (h.extended.differentiableAt (by simp)).hasFDerivAt
  have hh := DFunLike.congr_fun (hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x w.val)).fderiv v
  have he : extension V ∘ (fun y => (y,w.val)) = fun y => V (y,w) := by
    funext y
    simp [extension]
  rw [he] at hh
  exact hh.symm

theorem DA (a : Ambient) :
    fderiv ℝ (extension V) (x,w.val) (0,a) = Optical.angular V w x (CapArea.project w a) := by
  have hs := AngularChain.extension (SelectedRound.smooth_sphere h.smooth)
  have he := Cap.Outer.radial_zero (hs.differentiableAt (by simp))
  have hd := (h.extended.differentiableAt (by simp)).hasFDerivAt
  have hh := DFunLike.congr_fun
    (hd.comp w.val (hasFDerivAt_prodMk_right (𝕜 := ℝ) x w.val)).fderiv w.val
  have hz : fderiv ℝ (extension V) (x,w.val) (0,w.val) = 0 := hh.symm.trans he
  rw [SelectedRound.angular_apply hd.differentiableAt,Coercivity.project_apply]
  have hp : ((0:Ambient),a - ⟪w.val,a⟫ • w.val) =
      ((0:Ambient),a) - ⟪w.val,a⟫ • ((0:Ambient),w.val) := by ext <;> simp
  rw [hp,map_sub,map_smul,hz,smul_zero,sub_zero]

theorem D_bound (v a : Ambient) :
    |fderiv ℝ (extension V) (x,w.val) (v,a)| ≤ m * (‖v‖ + ‖a‖) := by
  have he : (v,a) = (v,(0:Ambient)) + ((0:Ambient),a) := by simp
  rw [he,map_add,h.DX,h.DA,mul_add]
  exact (abs_add_le ..).trans (add_le_add ((Optical.Dx V w x).le_of_opNorm_le h.dx v)
    (((Optical.angular V w x).le_of_opNorm_le h.angular _).trans
      (mul_le_mul_of_nonneg_left (Coercivity.project_le _ _) h.nonneg)))

theorem DAA (a b : planeAt w) :
    dd (extension V) (x,w.val) (0,a.val) (0,b.val) = hessian V w x a b := by
  let L : Ambient → Ambient × Ambient := fun z => (x,z)
  have hc : ContDiffAt ℝ ∞ L w.val := contDiffAt_const.prodMk contDiffAt_id
  have hh : dd L w.val = 0 := by
    have hl : fderiv ℝ L = fun _ => ContinuousLinearMap.inr ℝ Ambient Ambient :=
      funext fun z => (hasFDerivAt_prodMk_right (𝕜 := ℝ) x z).fderiv
    rw [dd,hl,fderiv_const_apply]
  have hd := linear_pre h.extended hc hh a.val b.val
  rw [show fderiv ℝ L w.val = ContinuousLinearMap.inr ℝ Ambient Ambient from
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x w.val).fderiv] at hd
  refine hd.symm.trans ?_
  have hs := AngularChain.extension (SelectedRound.smooth_sphere h.smooth)
  exact (derivative hs a.val b.val).symm.trans (Cap.Outer.angular_two hs a b)

theorem DXA (v : Ambient) (a : planeAt w) :
    dd (extension V) (x,w.val) (v,0) (0,a.val) = SelectedAngular.mixed V w x v a := by
  let L : Ambient → Ambient × Ambient := fun y => (y,w.val)
  let A := ContinuousLinearMap.apply ℝ ℝ ((0:Ambient),a.val)
  let B := ContinuousLinearMap.apply ℝ ℝ a
  have he : B ∘ Optical.angular V w =ᶠ[𝓝 x] A ∘ ((fderiv ℝ (extension V)) ∘ L) :=
    (SelectedRound.nearby h.smooth).mono fun _ hy => SelectedRound.angular_apply hy a
  have hL : HasFDerivAt L (ContinuousLinearMap.inl ℝ Ambient Ambient) x :=
    hasFDerivAt_prodMk_left x w.val
  have hd := ((h.extended.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [(B.hasFDerivAt.comp x ((SelectedRound.angular_smooth h.smooth).differentiableAt
    (by simp)).hasFDerivAt).fderiv,(A.hasFDerivAt.comp x (hd.comp x hL)).fderiv] at hh
  exact (DFunLike.congr_fun hh v).symm

end Pointwise
end Curvature.Initial.ShellAngular
