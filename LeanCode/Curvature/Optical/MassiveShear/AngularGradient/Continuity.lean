import Curvature.Optical.MassiveShear.AngularGradient.Coefficient
import Curvature.Optical.MassiveShear.Residual.Statement

/-!
# Continuity of the residual and of its angular derivative along a face

For `st:fd116-2:angular-gradient`. The fields of the split are continuous on the closed slab with
their angular derivatives. So the sizes of `Y` and `D_ωY` are continuous along every face up to the
caps, and their norms on the face are norms of measurable functions.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.PositivePhase
open Angular (Sphere Space planeAt)
open Heat.Parameter (Time)
open Parabolic (SpatialRegular spatialDeriv)
open PhaseSlab (chiHat)
open Sharp (X)
open Sharp.Frame (Word)

namespace Face

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ) {r : ℕ}

/-- The components of a continuous tensor are continuous along the face. -/
theorem comp_continuousOn {A : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hA : ContinuousOn A (ClosedData.cylinder 0 S Space)) :
    ContinuousOn (F.comp A) (ClosedData.cylinder 0 S X) := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun w => ?_)
  exact (hA.comp F.Φ_continuousOn fun _ hz => ⟨hz.1,mem_univ _⟩).eval
    (continuousOn_pi.mpr fun i _ hz => (F.E_smooth hz (w i)).continuousWithinAt)

/-- The size of the difference of a smooth screen tensor and a continuous tensor. -/
theorem mag_sub_continuousOn {A B M : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hA : G.phase.ScreenTensor θ A) (hB : ContinuousOn B (ClosedData.cylinder 0 S Space))
    (hM : ∀ z ∈ ClosedData.cylinder 0 S X, ∀ w : Word r, M (F.Φ z) (fun i => F.E z (w i)) =
      A (F.Φ z) (fun i => F.E z (w i)) - B (F.Φ z) fun i => F.E z (w i)) :
    ContinuousOn (G.mag θ M ∘ F.Φ) (ClosedData.cylinder 0 S X) := by
  refine ((F.comp_contDiffOn hA).continuousOn.sub (F.comp_continuousOn hB)).norm.congr
    fun z hz => ?_
  refine (F.norm_comp hz M).symm.trans (congrArg norm (PiLp.ext fun w => ?_))
  exact hM z hz w

end Face

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (v : ℝ) (θ : Sphere)
include H

/-- The field `X` and its angular derivatives are continuous on the closed slab. -/
theorem Split.angular_continuousOn (ν : TangentSpace 𝓘(ℝ,X) θ) :
    ContinuousOn (fun p => U p θ) (ClosedData.cylinder 0 S Space) ∧
      ContinuousOn (fun p => AngularGeometry.angular X (U p) θ ν)
        (ClosedData.cylinder 0 S Space) := by
  have hψ : chartAt X θ ∈ maximalAtlas 𝓘(ℝ,X) ∞ Sphere := chart_mem_maximalAtlas θ
  have hθ : θ ∈ (chartAt X θ).source := mem_chart_source X θ
  have h := (H.spatialRegular hψ).1
  let ι : ℝ × Space → ℝ × Space × X := fun p => (p.1,p.2,chartAt X θ θ)
  have hι : Continuous ι := by fun_prop
  have hm : MapsTo ι (ClosedData.cylinder 0 S Space)
      (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ (chartAt X θ).target)) :=
    fun p hp => ⟨hp.1,mem_univ _,(chartAt X θ).map_source hθ⟩
  refine ⟨(h.cont.comp hι.continuousOn hm).congr fun p _ => ?_,?_⟩
  · change U p θ = U p ((chartAt X θ).symm (chartAt X θ θ))
    rw [(chartAt X θ).left_inv hθ]
  · have hd := (h.continuous_deriv le_top).comp hι.continuousOn hm
    refine (hd.clm_apply (continuousOn_const (c := ((0 : Space),turn (chartAt X θ) θ ν)))).congr
      fun p hp => ?_
    have h₁ := h.hasFDerivAt le_top (ι p) (hm hp)
    have h₂ : HasFDerivAt (fun y : X => ((p.2,y) : Space × X))
        (ContinuousLinearMap.inr ℝ Space X) (chartAt X θ θ) := hasFDerivAt_prodMk_right p.2 _
    have h₃ := h₁.comp (chartAt X θ θ) h₂
    exact angular_chart hψ isOpen_univ ⟨hθ,mem_univ θ⟩ h₃
      (fun θ' hθ' => congrArg (U p) ((chartAt X θ).left_inv hθ'.1).symm) ν

/-- The sizes of the residual and of its angular derivative are continuous along a face. -/
theorem Split.residual_continuousOn (ϑ : planeAt θ) :
    ContinuousOn (D.mag θ (fun p => D.residual U p θ) ∘ (D.face v θ).Φ)
        (ClosedData.cylinder 0 S X) ∧
      ContinuousOn (D.mag θ (D.residualD U ϑ) ∘ (D.face v θ).Φ)
        (ClosedData.cylinder 0 S X) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨h₁,h₂⟩ := H.angular_continuousOn θ (direction θ ϑ)
  refine ⟨(D.face v θ).mag_sub_continuousOn (screen_tensor (chiHat_screen D.phase) hθ) h₁
    fun z _ w => rfl,(D.face v θ).mag_sub_continuousOn
      (dang_tensor (chiHat_screen D.phase) hθ (direction θ ϑ)) h₂ fun z hz w => ?_⟩
  let t : Time S := ⟨z.1,hz.1⟩
  have hp : ((D.face v θ).Φ z).1 ∈ Icc 0 S := hz.1
  have e₁ : D.at U t ((D.face v θ).Φ z) = U ((D.face v θ).Φ z) :=
    funext fun θ' => (H.at_value t ((D.face v θ).x z) θ').1
  have e₂ := ScreenField.dang_sub (chiHat_screen D.phase) (H.fields t).1 hp hθ (direction θ ϑ)
  rw [e₁] at e₂
  have e₃ : D.phase.dang ((D.face v θ).Φ z) (U ((D.face v θ).Φ z)) θ (direction θ ϑ)
      (fun i => (D.face v θ).E z (w i)) = AngularGeometry.angular X (U ((D.face v θ).Φ z)) θ
          (direction θ ϑ) fun i => (D.face v θ).E z (w i) := by
    have e₄ : (fun θ' => AngularGeometry.pull (D.phase.proj ((D.face v θ).Φ z) θ')
        (U ((D.face v θ).Φ z) θ')) = U ((D.face v θ).Φ z) := funext (H.screen₂ _ hp)
    rw [PositivePhase.dang,e₄]
    exact pull_eq _ fun i => ((D.face v θ).screenPair hz).fix hp hθ (w i)
  exact (DFunLike.congr_fun e₂ _).trans (congrArg (_ - ·) e₃)

end Prepared

end Curvature.Optical.MassiveShear
