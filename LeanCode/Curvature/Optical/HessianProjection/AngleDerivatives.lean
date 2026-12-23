import Curvature.Optical.HessianProjection.AngleFunctions
import Curvature.Optical.MassiveShear.NormalMaps
import Curvature.Optical.PhaseSlab.Incoming

/-!
# Derivatives of the normals

Lemma `st:PIV-B2:normal-derivatives`. For a slice vector `Y` one has `∇_YN = ΘY + γ(Y,N)α` with
`Θ = χ + ΠkΠ`, `α = -Π∇log b ∈ N^⊥`, and `k, χ, Θ` are symmetric. The four special cases follow
from the projections of `U, V, N'` to the two screens.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ θ' : A}

theorem metric_spatial (Y Z : E) : D.metric p ((0:ℝ),Y) ((0:ℝ),Z) = D.slice p Y Z := by
  rw [PhaseSlab.metric_slice]
  simp

/-- `γ(W,ΠZ) = γ(W,Z)` for `W` tangent to the level. -/
theorem pair_projN {W : E} (hW : D.slice p W (PhaseSlab.normal P p θ) = 0) (Z : E) :
    D.slice p W (projN P p θ Z) = D.slice p W Z := by
  rw [projN_apply P,map_sub,map_smul,hW,smul_zero,sub_zero]

/-- The time vector is orthogonal to the slices. -/
theorem time_pair (p : ℝ × M) (Y : E) : D.metric p (D.T p) ((0:ℝ),Y) = 0 := by
  rw [PhaseSlab.metric_slice]
  simp [NormalSlab.T]

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]
    (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

/-- `γ(∇_YN,N) = 0`, since `|N| = 1`. -/
theorem nablaN_normal (Y : E) : D.slice p (nablaN P p θ Y) (PhaseSlab.normal P p θ) = 0 := by
  have h := metric_rule D (smooth_normal P hθ) (smooth_normal P hθ) hp ((0:ℝ),Y)
  have h₁ (q : ℝ × M) (hq : q.1 ∈ J.carrier) :
      D.metric q ((0:ℝ),PhaseSlab.normal P q θ) ((0:ℝ),PhaseSlab.normal P q θ) = 1 :=
    (metric_spatial _ _).trans (PhaseSlab.normal_unit P hq hθ)
  have h₂ : D.metric p (D.cov p (fun q => ((0:ℝ),PhaseSlab.normal P q θ)) ((0:ℝ),Y))
      ((0:ℝ),PhaseSlab.normal P p θ) =
        D.slice p (nablaN P p θ Y) (PhaseSlab.normal P p θ) := by
    rw [PhaseSlab.metric_slice,mul_zero,zero_add]
    rfl
  have h₃ : D.metric p ((0:ℝ),PhaseSlab.normal P p θ)
      (D.cov p (fun q => ((0:ℝ),PhaseSlab.normal P q θ)) ((0:ℝ),Y)) =
        D.slice p (nablaN P p θ Y) (PhaseSlab.normal P p θ) := by
    rw [PhaseSlab.metric_slice,mul_zero,zero_mul,zero_add,slice_symm D hp]
    rfl
  rw [diff_constant h₁ hp,zero_apply,h₂,h₃] at h
  linarith

/-- `γ(∇_YN,Z) = 𝐠(𝐃_YL-𝐃_YT,Z)`. -/
theorem nablaN_pair (Y Z : E) : D.slice p (nablaN P p θ Y) Z =
    D.metric p ((P.jet p θ).DL ((0:ℝ),Y) - (P.jet p θ).DT ((0:ℝ),Y)) ((0:ℝ),Z) := by
  rw [← cov_N P hp hθ,PhaseSlab.metric_slice,mul_zero,zero_add]
  rfl

/-- `ΘY = ∇_{ΠY}N` for the endomorphism of `Θ`. -/
theorem endo_theta (Y : E) : endo D p (Theta P p θ) Y = nablaN P p θ (projN P p θ Y) := by
  refine (slice_invertible (D := D) hp).injective (ContinuousLinearMap.ext fun Z => ?_)
  rw [endo_pair hp]
  exact pair_projN P (nablaN_normal P hp hθ _) Z

/-- `Θ(Y,Z) = χ(Y,Z) + k(ΠY,ΠZ)`. -/
theorem theta_split (Y Z : E) : Theta P p θ Y Z =
    chi P p θ Y Z + D.k p (projN P p θ Y) (projN P p θ Z) := by
  have h := theta_eq P hp hθ ((0:ℝ),Y) ((0:ℝ),Z)
  rw [proj_slice,proj_slice] at h
  refine h.symm.trans ?_
  change (P.jet p θ).chi ((0:ℝ),Y) ((0:ℝ),Z) + (P.jet p θ).eta ((0:ℝ),Y) ((0:ℝ),Z) = _
  refine congrArg (_ + ·) ?_
  change (P.jet p θ).k (P.proj p θ ((0:ℝ),Y)) (P.proj p θ ((0:ℝ),Z)) = _
  rw [proj_slice,proj_slice]
  rfl

/-- The forms `k, χ, Θ` are symmetric. -/
theorem forms_symm (Y Z : E) : D.k p Y Z = D.k p Z Y ∧ chi P p θ Y Z = chi P p θ Z Y ∧
    Theta P p θ Y Z = Theta P p θ Z Y := by
  have hl := P.laws hp hθ
  have h₁ (Y Z : E) : D.k p Y Z = D.k p Z Y :=
    hl.k_symm (X := ((0:ℝ),Y)) (Y := ((0:ℝ),Z)) (time_pair p Y) (time_pair p Z)
  have h₂ : chi P p θ Y Z = chi P p θ Z Y := hl.chi_symm (0,Y) (0,Z)
  exact ⟨h₁ Y Z,h₂,by rw [theta_split P hp hθ,theta_split P hp hθ,h₂,h₁]⟩

/-- `α = -Π∇log b` is tangent to the level. -/
theorem alpha_eq : alpha P p θ = -projN P p θ (D.grad p fun q => Real.log (P.b q θ)) ∧
    D.slice p (alpha P p θ) (PhaseSlab.normal P p θ) = 0 := by
  have h₀ := nablaN_normal P hp hθ (PhaseSlab.normal P p θ)
  refine ⟨(slice_invertible (D := D) hp).injective (ContinuousLinearMap.ext fun Z => ?_),h₀⟩
  have hl := P.laws hp hθ
  let N := PhaseSlab.normal P p θ
  let W := projN P p θ Z
  have hW : D.slice p N W = 0 := by
    rw [slice_symm D hp]
    exact projN_normal P hp hθ Z
  have h₁ : D.slice p (alpha P p θ) W = D.slice p (alpha P p θ) Z := pair_projN P h₀ Z
  have hN : (P.jet p θ).N = ((0:ℝ),N) := rfl
  have hL : D.metric p (P.jet p θ).L ((0:ℝ),W) = 0 := by
    change D.metric p (D.T p + ((0:ℝ),N)) ((0:ℝ),W) = 0
    rw [map_add,add_apply,time_pair,metric_spatial,hW,add_zero]
  have hLN : D.metric p (P.jet p θ).L ((0:ℝ),N) = 1 := by
    change D.metric p (D.T p + ((0:ℝ),N)) ((0:ℝ),N) = 1
    rw [map_add,add_apply,time_pair,metric_spatial,zero_add]
    exact PhaseSlab.normal_unit P hp hθ
  have o := hl.optical ((0:ℝ),N) ((0:ℝ),W)
  have t := hl.time ((0:ℝ),N) ((0:ℝ),W)
  have e₁ := hl.DL_L ((0:ℝ),W)
  have e₂ := hl.DL_T ((0:ℝ),W)
  have e₃ : (P.jet p θ).k ((0:ℝ),W) (P.jet p θ).N =
      -D.metric p ((P.jet p θ).DT ((0:ℝ),W)) ((0:ℝ),N) := rfl
  have e₄ : D.metric p ((P.jet p θ).DL ((0:ℝ),W)) (D.T p) +
      D.metric p ((P.jet p θ).DL ((0:ℝ),W)) ((0:ℝ),N) = 0 := by
    rw [← map_add]
    exact e₁
  have e₅ : D.metric p ((P.jet p θ).DL ((0:ℝ),W)) (D.T p) =
      (P.jet p θ).k ((0:ℝ),W) (P.jet p θ).N := e₂
  change D.metric p ((P.jet p θ).DL ((0:ℝ),N)) ((0:ℝ),W) - (P.jet p θ).db ((0:ℝ),N) *
    D.metric p (P.jet p θ).L ((0:ℝ),W) = D.metric p ((P.jet p θ).DL ((0:ℝ),W)) ((0:ℝ),N) -
      (P.jet p θ).db ((0:ℝ),W) * D.metric p (P.jet p θ).L ((0:ℝ),N) at o
  change D.metric p ((P.jet p θ).DT ((0:ℝ),N)) ((0:ℝ),W) - (P.jet p θ).dn ((0:ℝ),N) *
    D.metric p (D.T p) ((0:ℝ),W) = D.metric p ((P.jet p θ).DT ((0:ℝ),W)) ((0:ℝ),N) -
      (P.jet p θ).dn ((0:ℝ),W) * D.metric p (D.T p) ((0:ℝ),N) at t
  rw [hL,hLN,mul_zero,mul_one,sub_zero] at o
  rw [time_pair,time_pair,mul_zero,mul_zero,sub_zero,sub_zero] at t
  have a : D.slice p (alpha P p θ) W = -(P.jet p θ).db ((0:ℝ),W) := by
    refine (nablaN_pair P hp hθ N W).trans ?_
    rw [map_sub,sub_apply,o,t]
    linarith
  have b : (P.jet p θ).db ((0:ℝ),W) =
      D.slice p (D.grad p fun q => Real.log (P.b q θ)) W :=
    (diff_slice (P.smooth_logb hθ) hp D W).trans (D.grad_pair hp _ W).symm
  rw [← h₁,a,b,map_neg,neg_apply,projN_symm P hp]

/-- **Lemma** `st:PIV-B2:normal-derivatives`, the formula for all slice vectors. -/
theorem normal_derivatives :
    (∀ Y, nablaN P p θ Y = endo D p (Theta P p θ) Y +
      D.slice p Y (PhaseSlab.normal P p θ) • alpha P p θ) ∧
    alpha P p θ = -projN P p θ (D.grad p fun q => Real.log (P.b q θ)) ∧
    D.slice p (alpha P p θ) (PhaseSlab.normal P p θ) = 0 ∧
    (∀ Y Z, Theta P p θ Y Z = chi P p θ Y Z + D.k p (projN P p θ Y) (projN P p θ Z)) ∧
    ∀ Y Z, D.k p Y Z = D.k p Z Y ∧ chi P p θ Y Z = chi P p θ Z Y ∧
      Theta P p θ Y Z = Theta P p θ Z Y := by
  obtain ⟨h₁,h₂⟩ := alpha_eq P hp hθ
  refine ⟨fun Y => ?_,h₁,h₂,theta_split P hp hθ,forms_symm P hp hθ⟩
  rw [endo_theta P hp hθ,projN_apply P,map_sub,map_smul]
  exact (sub_add_cancel _ _).symm

/-- **Lemma** `st:PIV-B2:normal-derivatives`, the four special cases. -/
theorem angle_derivatives (hθ' : θ' ∈ O) :
    nablaN P p θ (U P p θ θ') = sinSq P p θ θ' • alpha P p θ -
      s P p θ θ' • endo D p (Theta P p θ) (V P p θ θ') ∧
    nablaN P p θ' (U P p θ θ') = endo D p (Theta P p θ') (U P p θ θ') ∧
    nablaN P p θ (PhaseSlab.normal P p θ') = endo D p (Theta P p θ) (V P p θ θ') +
      s P p θ θ' • alpha P p θ ∧
    nablaN P p θ (V P p θ θ') = endo D p (Theta P p θ) (V P p θ θ') := by
  obtain ⟨a₁,a₂,a₃,-,-,-⟩ := angle_pairings P hp hθ hθ'
  obtain ⟨b₁,b₂,b₃,-,b₅,-⟩ := angle_projections P hp hθ hθ'
  have h := (normal_derivatives P hp hθ).1
  have h' := (normal_derivatives P hp hθ').1
  have e (Y : E) := endo_theta P hp hθ Y
  have hV : endo D p (Theta P p θ) (V P p θ θ') = nablaN P p θ (V P p θ θ') := by rw [e,b₂]
  refine ⟨?_,?_,?_,?_⟩
  · rw [h,e,b₁,a₃,map_smul,hV]
    module
  · rw [h',a₁,zero_smul,add_zero]
  · rw [h,e,b₅,s_symm P hp,hV]
  · rw [h,a₂,zero_smul,add_zero]

end Curvature.Optical.Canonical
