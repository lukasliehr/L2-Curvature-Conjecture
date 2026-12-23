import Curvature.Optical.InitialCap.Slab.CapIdentify

/-!
# Angular derivatives of the signed phases

For Definition `st:fm115-2:assembly-input`. The signed phases satisfy `U_σ(t,x,ω) = -u₋(t,x,ω₀)`
with `ω₀ = ω` for `U₋` and `ω₀ = -ω` for `U₊`. Directional derivatives of a field at `ω₀` in the
direction e become derivatives in the direction e or -e, and a second angular derivative takes the
reflected pair `(-e,-f)`. These maps of the tangent planes preserve round lengths.
-/

open Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Annulus (Parameters)
open Angular (Sphere Space planeAt)
open NormalData (plus minus signs)

variable (σ : NormalData.Sign) (w : Sphere)

theorem seedAngle_plane : planeAt w = planeAt (seedAngle σ w) := by
  rcases signs σ with rfl | rfl
  · rw [seedAngle_plus,SignedChart.plane_neg]
  · rw [seedAngle_minus]

/-- The differential of `ω ↦ ω₀` on the tangent plane, which is e for `U₋` and -e for `U₊`. -/
def seedTurn : planeAt w ≃ₗᵢ[ℝ] planeAt (seedAngle σ w) :=
  (LinearIsometryEquiv.ofEq _ _ (seedAngle_plane σ w)).trans
    (if σ.val = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ _)

theorem seedTurn_val (e : planeAt w) : (seedTurn σ w e).val = -σ.val • e.val := by
  have h₀ : (LinearIsometryEquiv.ofEq _ _ (seedAngle_plane σ w) e).val = e.val :=
    LinearIsometryEquiv.coe_ofEq_apply _ e
  rw [seedTurn,LinearIsometryEquiv.trans_apply]
  generalize LinearIsometryEquiv.ofEq _ _ (seedAngle_plane σ w) e = q at h₀ ⊢
  by_cases h : σ.val = 1
  · rw [if_pos h,h,neg_one_smul,LinearIsometryEquiv.coe_neg,Submodule.coe_neg,h₀]
  · have h' : σ.val = -1 := by
      rcases signs σ with rfl | rfl
      exacts [absurd rfl h,rfl]
    rw [if_neg h,h',neg_neg,one_smul,LinearIsometryEquiv.coe_refl,id,h₀]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Sphere → E)

private theorem derivatives_neg {w' : Sphere} (h : w' = -w) {e f : planeAt w} {e' f' : planeAt w'}
    (he : e'.val = -e.val) (hf : f'.val = -f.val) :
    AngularChain.d (fun q => z (-q)) w e = AngularChain.d z w' e' ∧
      AngularChain.H (fun q => z (-q)) w e f = AngularChain.H z w' e' f' := by
  subst h
  have h₁ : e' = -turnPlane w e := Subtype.ext he
  have h₂ : f' = -turnPlane w f := Subtype.ext hf
  obtain ⟨hl,hr,hd⟩ := angle_linear z (-w)
  rw [h₁,h₂,d_antipode,H_antipode]
  exact ⟨(hd.map_neg _).symm,(((hl _).map_neg _).trans
    ((congrArg Neg.neg ((hr _).map_neg _)).trans (neg_neg _))).symm⟩

private theorem derivatives_same {w' : Sphere} (h : w' = w) {e f : planeAt w}
    {e' f' : planeAt w'} (he : e'.val = e.val) (hf : f'.val = f.val) :
    AngularChain.d z w e = AngularChain.d z w' e' ∧
      AngularChain.H z w e f = AngularChain.H z w' e' f' := by
  subst h
  rw [Subtype.ext he,Subtype.ext hf]
  exact ⟨rfl,rfl⟩

/-- First and second angular derivatives of `ω ↦ z(ω₀)`. -/
theorem seedAngle_derivatives (e f : planeAt w) :
    AngularChain.d (fun q => z (seedAngle σ q)) w e =
        AngularChain.d z (seedAngle σ w) (seedTurn σ w e) ∧
      AngularChain.H (fun q => z (seedAngle σ q)) w e f =
        AngularChain.H z (seedAngle σ w) (seedTurn σ w e) (seedTurn σ w f) := by
  have hv (e : planeAt w) := seedTurn_val σ w e
  rcases signs σ with rfl | rfl
  · rw [show (fun q => z (seedAngle plus q)) = fun q => z (-q) from
      funext fun q => congrArg z (seedAngle_plus q)]
    exact derivatives_neg w z (seedAngle_plus w) ((hv e).trans (neg_one_smul ℝ _))
      ((hv f).trans (neg_one_smul ℝ _))
  · have h₁ : -(minus : ℝ) = 1 := neg_neg 1
    rw [show (fun q => z (seedAngle minus q)) = z from
      funext fun q => congrArg z (seedAngle_minus q)]
    exact derivatives_same w z (seedAngle_minus w)
      ((hv e).trans (by rw [h₁,one_smul])) ((hv f).trans (by rw [h₁,one_smul]))

namespace CommonCap

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {P : CommonChoices p} {S h η : ℝ} (D : CommonCap P S h η)

/-- The first and second angular derivatives of `U_σ` are those of `-u₋` at `ω₀` in the directions
`±e` and in the pair `(±e,±f)` with equal signs. -/
theorem phase_derivatives {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (e f : planeAt w) :
    AngularChain.d (fun q => (D.graph.branch σ q).d.U (t,x)) w e =
        AngularChain.d (fun q => -D.buffer.u (t,x,q)) (seedAngle σ w) (seedTurn σ w e) ∧
      AngularChain.H (fun q => (D.graph.branch σ q).d.U (t,x)) w e f =
        AngularChain.H (fun q => -D.buffer.u (t,x,q)) (seedAngle σ w) (seedTurn σ w e)
          (seedTurn σ w f) := by
  rw [show (fun q => (D.graph.branch σ q).d.U (t,x)) = fun q => -D.buffer.u (t,x,seedAngle σ q) from
    funext fun q => D.signed_identity σ q ht x]
  exact seedAngle_derivatives σ w (fun q => -D.buffer.u (t,x,q)) e f

end CommonCap
end Curvature.Optical.InitialCap
