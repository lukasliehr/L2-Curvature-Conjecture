import Curvature.Optical.MassiveShear.Differentiation.Statement
import Curvature.Optical.MassiveShear.Residual.Fields

/-!
# Commuting the residual block

`st:fd116-2:angular-equations`. For `U = (X,V)` with the real fields `X` and `Z = iV` the pair
`R = (Y,-V) = (Y,iZ)` satisfies `(D+i)R = (iχ̂,√2(-β+𝒬))` at every point of a cut. Its angular
derivative `W = (F,-D_ωV)` is the difference of the angular derivatives of `(χ̂,0)` and `U`, which
belong to the domain of the closure. So `W = (D+i)⁻¹g` with the explicit pair `g`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open AngularGeometry.PositivePhase
open Heat.Parameter (Time)
open Massive (W₂)
open PhaseSlab (chiHat)
open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ) (y : X)

theorem skewPair_sub (U U' : (ℝ × Space) [×2]→L[ℝ] ℝ) (V V' : (ℝ × Space) [×1]→L[ℝ] ℝ) :
    C.skewPair (U - U') (V - V') y = C.skewPair U V y - C.skewPair U' V' y := by
  have h₁ := C.pair_sub y 0 0 V V'
  have h₂ := C.pair_sub y U U' 0 0
  rw [sub_zero] at h₁ h₂
  rw [skewPair,skewPair,skewPair,h₁,h₂,smul_sub]
  abel

/-- The components of the pair `(iU,V)`. -/
def rotatedPair (U : (ℝ × Space) [×2]→L[ℝ] ℝ) (V : (ℝ × Space) [×1]→L[ℝ] ℝ) (y : X) : W₂ :=
  Complex.I • C.pair U 0 y + C.pair 0 V y

theorem imagePair_neg (U : (ℝ × Space) [×2]→L[ℝ] ℝ) (V : (ℝ × Space) [×1]→L[ℝ] ℝ) :
    C.imagePair (-U) V y = C.rotatedPair U V y := by
  have h := C.pair_neg y U 0
  rw [neg_zero] at h
  rw [imagePair,rotatedPair,h,smul_neg,sub_neg_eq_add,add_comm]

end Sheet

section Terms

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) (v : ℝ) (θ : Sphere) (t : Time S)

/-- The components along a cut of `R = (Y,-V)`, where `V = -iZ`. -/
def Prepared.residualPair : X → W₂ :=
  (D.sheet v θ t).skew (fun p => D.residual U p θ) fun p => -Z p θ

/-- The components along a cut of `g⁰ = (iχ̂,√2(-β+𝒬))`. -/
def Prepared.residualSource (y : X) : W₂ :=
  (D.sheet v θ t).rotatedPair (AngularGeometry.two (chiHat D.phase ((D.sheet v θ t).Φ y) θ))
    (√2 • AngularGeometry.one (-D.phase.beta ((D.sheet v θ t).Φ y) θ +
      D.quadratic ((D.sheet v θ t).Φ y) θ)) y

/-- The components along a cut of `W = (F,-D_ωV)` with `F = D_ωY` and `V = -iZ`. -/
def Prepared.residualAngular (ν : TangentSpace 𝓘(ℝ,X) θ) : X → W₂ := (D.sheet v θ t).skew
  (fun p => D.phase.dang p (D.residual U p) θ ν) fun p => -D.phase.dang p (Z p) θ ν

/-- The components along a cut of `g = (g₁,g₂)`, where `g₁ = iD_ωχ̂ - √2[D_ω,d_P]V|_stf` is
`i` times `residualFirst` and `g₂` is `√2` times `residualSecond`. -/
def Prepared.residualImage (ν : TangentSpace 𝓘(ℝ,X) θ) (y : X) : W₂ :=
  (D.sheet v θ t).rotatedPair (D.residualFirst Z t ((D.sheet v θ t).Φ y) θ ν)
    (√2 • AngularGeometry.one (D.residualSecond U t ((D.sheet v θ t).Φ y) θ ν)) y

end Terms

section Equations

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (v : ℝ) (θ : Sphere)
    (t : Time S)
include H

set_option maxRecDepth 4000 in
/-- `(D+i)R = g⁰` at every point of a cut. -/
theorem Prepared.Split.residualPair_equation (y : X) :
    shifted (D.cut v θ t) (D.residualPair U Z v θ t) y = D.residualSource v θ t y := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have he : D.residualPair U Z v θ t = (D.sheet v θ t).skew
      (fun p => D.residual (D.at U t) p θ) fun p => -D.at Z t p θ := by
    funext y
    have h₁ := congrFun (H.residual_value t ((D.sheet v θ t).κ y)) θ
    have h₂ := (H.at_value t ((D.sheet v θ t).κ y) θ).2
    exact (congrArg₂ (fun a b => (D.sheet v θ t).skewPair a b y) h₁ (congrArg Neg.neg h₂)).symm
  have h := H.residual_block θ t ((D.sheet v θ t).κ y)
  have h₁ := (D.sheet v θ t).shifted_skew y (screen_tensor (H.residual_field t) hθ)
    (screen_tensor (ScreenField.neg (H.fields t).2) hθ)
    fun y => H.residual_stf θ t ((D.sheet v θ t).κ y)
  rw [he]
  refine h₁.trans ?_
  rw [Prepared.residualSource,← Sheet.imagePair_neg]
  refine congrArg₂ (fun a b => (D.sheet v θ t).imagePair a b y) ?_ ?_
  · exact (congrArg (· - _) (congrArg Prod.fst h)).trans (sub_sub_cancel_left _ _)
  · refine (congrArg (· + _) (congrArg Prod.snd h)).trans ((sub_add_cancel _ _).trans ?_)
    rw [← map_sub,neg_add_eq_sub]
    rfl

/-- The pair `W` formed with the smooth extensions of the fields. -/
theorem Prepared.Split.residualAngular_at (ν : TangentSpace 𝓘(ℝ,X) θ) :
    D.residualAngular U Z v θ t ν = (D.sheet v θ t).skew
      (fun p => D.phase.dang p (D.residual (D.at U t) p) θ ν)
      fun p => D.phase.dang p (fun θ => -D.at Z t p θ) θ ν := by
  funext y
  have h₁ : D.residual (D.at U t) ((D.sheet v θ t).Φ y) = D.residual U ((D.sheet v θ t).Φ y) :=
    H.residual_value t ((D.sheet v θ t).κ y)
  have h₂ : D.at Z t ((D.sheet v θ t).Φ y) = Z ((D.sheet v θ t).Φ y) :=
    funext fun θ' => (H.at_value t ((D.sheet v θ t).κ y) θ').2
  have h₃ := dang_neg_screen (P := D.phase) (p := (D.sheet v θ t).Φ y) (D.sheet v θ t).time
    (mem_univ θ) ν (H.fields t).2
  rw [Prepared.residualAngular,Sheet.skew,Sheet.skew,h₁,h₃,h₂]

set_option maxRecDepth 4000 in
/-- `(D+i)W = g` at every point of a cut. -/
theorem Prepared.Split.residualAngular_equation (ν : TangentSpace 𝓘(ℝ,X) θ) (y : X) :
    shifted (D.cut v θ t) (D.residualAngular U Z v θ t ν) y = D.residualImage U Z v θ t ν y := by
  have h := H.residual_angular θ t ν ((D.sheet v θ t).κ y)
  have h₁ := (D.sheet v θ t).shifted_skew y
    (dang_tensor (H.residual_field t) (mem_univ θ) ν)
    (dang_tensor (ScreenField.neg (H.fields t).2) (mem_univ θ) ν)
    fun y => H.residual_angular_stf θ t ν ((D.sheet v θ t).κ y)
  have h₂ : (t.val,(D.sheet v θ t).κ y) = (D.sheet v θ t).Φ y := rfl
  rw [h₂] at h
  beta_reduce at h₁
  rw [h.1,h.2] at h₁
  rw [H.residualAngular_at v θ t ν,Prepared.residualImage,← Sheet.imagePair_neg]
  exact h₁

/-- `W` belongs to the domain of the closure of `D` on every cut. -/
theorem Prepared.Split.residualAngular_domain (ν : TangentSpace 𝓘(ℝ,X) θ) :
    D.InDomain v θ t (D.residualAngular U Z v θ t ν) := by
  have he : D.residualAngular U Z v θ t ν =
      D.angularShear v θ t ν - D.angularU U Z v θ t ν := by
    funext y
    have h₁ : D.at U t ((D.sheet v θ t).Φ y) = U ((D.sheet v θ t).Φ y) :=
      funext fun θ' => (H.at_value t ((D.sheet v θ t).κ y) θ').1
    have h₂ := ScreenField.dang_sub (chiHat_screen D.phase) (H.fields t).1
      (p := (D.sheet v θ t).Φ y) (D.sheet v θ t).time (mem_univ θ) ν
    rw [h₁] at h₂
    refine Eq.trans ?_ ((D.sheet v θ t).skewPair_sub y _ _ _ _)
    exact congrArg₂ (fun a b => (D.sheet v θ t).skewPair a b y) h₂ (zero_sub _).symm
  rw [he]
  exact (D.angularShear_domain v θ t ν).sub (H.angularU_domain v θ t ν)

theorem Prepared.Split.residualImage_memLp (ν : TangentSpace 𝓘(ℝ,X) θ) :
    MemLp (D.residualImage U Z v θ t ν) 2 (D.cut v θ t).area :=
  (H.residualAngular_domain v θ t ν).shifted_memLp.ae_eq
    (.of_forall fun y => H.residualAngular_equation v θ t ν y)

end Equations

section Statement

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}

/-- The assertions on the pair of real fields `U = X` and `Z = iV` of the prepared split. The
tensor `F = D_ωY` is a symmetric trace-free screen tensor on the closed slab. The equations
`(D+i)R = g⁰` and `(D+i)W = g` hold at every point of every cut, `g` is square integrable for the
area and `W = (D+i)⁻¹g`. The one-form `𝔗` and the angular derivative of `𝒬` satisfy the bounds with
the constant `5`. The derivatives in `ω` are taken along an arbitrary tangent vector `ν`, and
`A = d_ωN(ν)`. -/
structure Prepared.AngularEquations (D : Prepared K T prof S h η)
    (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) : Prop where
  screen {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) (ν : TangentSpace 𝓘(ℝ,X) θ) :
    AngularGeometry.pull (D.phase.proj p θ) (D.phase.dang p (D.residual U p) θ ν) =
      D.phase.dang p (D.residual U p) θ ν
  symmetric {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) (ν : TangentSpace 𝓘(ℝ,X) θ)
    (Y Y' : ℝ × Space) : D.phase.dang p (D.residual U p) θ ν ![Y,Y'] =
      D.phase.dang p (D.residual U p) θ ν ![Y',Y]
  traceFree {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) (ν : TangentSpace 𝓘(ℝ,X) θ) :
    D.slab.contract p 0 0 (D.phase.dang p (D.residual U p) θ ν) ![] = 0
  residual (v : ℝ) (θ : Sphere) (t : Time S) (y : X) :
    shifted (D.cut v θ t) (D.residualPair U Z v θ t) y = D.residualSource v θ t y
  angular (v : ℝ) (θ : Sphere) (t : Time S) (ν : TangentSpace 𝓘(ℝ,X) θ) (y : X) :
    shifted (D.cut v θ t) (D.residualAngular U Z v θ t ν) y = D.residualImage U Z v θ t ν y
  inverse (v : ℝ) (θ : Sphere) (t : Time S) (ν : TangentSpace 𝓘(ℝ,X) θ) :
    ∃ (h₁ : MemLp (D.residualAngular U Z v θ t ν) 2 (D.cut v θ t).area)
      (h₂ : MemLp (D.residualImage U Z v θ t ν) 2 (D.cut v θ t).area),
        h₁.toLp _ = D.inverse v θ t (h₂.toLp _)
  twist_bound {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) (ν : TangentSpace 𝓘(ℝ,X) θ) :
    D.phase.size p θ (AngularGeometry.one (D.residualTwist U p θ ν)) ≤
      5 * √(D.slab.metric p (D.phase.W p θ ν) (D.phase.W p θ ν)) *
        D.phase.size p θ (AngularGeometry.two (D.phase.jet p θ).theta) *
          D.phase.size p θ (D.residual U p θ)
  quadratic_bound {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) (ν : TangentSpace 𝓘(ℝ,X) θ) :
    D.phase.size p θ (AngularGeometry.one (D.phase.dang₁ p (D.quadratic p) θ ν)) ≤
      5 * (D.phase.size p θ (AngularGeometry.two (D.phase.dchi p θ ν)) *
          D.phase.size p θ (AngularGeometry.one (D.phase.jet p θ).kappa) +
        D.phase.size p θ (AngularGeometry.two (D.phase.jet p θ).chi) *
          D.phase.size p θ (AngularGeometry.two (D.phase.jet p θ).eta) *
            √(D.slab.metric p (D.phase.W p θ ν) (D.phase.W p θ ν)))

/-- `st:fd116-2:angular-equations`. The residual block and its angular derivative for every pair of
real fields representing the prepared split. -/
theorem Prepared.Split.angularEquations {D : Prepared K T prof S h η}
    {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) :
    D.AngularEquations U Z := by
  have hs {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) (ν : TangentSpace 𝓘(ℝ,X) θ) :
      AngularGeometry.pull (D.phase.proj p θ) (D.phase.dang p (D.residual U p) θ ν) =
        D.phase.dang p (D.residual U p) θ ν := by
    have h := (dang_tensor (H.residual_field ⟨p.1,hp⟩) (mem_univ θ) ν).screen p hp
    rwa [H.residual_value ⟨p.1,hp⟩ p.2] at h
  have hf {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) (ν : TangentSpace 𝓘(ℝ,X) θ) :
      (D.phase.jet p θ).stf (D.phase.dang p (D.residual U p) θ ν) =
        D.phase.dang p (D.residual U p) θ ν := by
    have h := H.residual_angular_stf θ ⟨p.1,hp⟩ ν p.2
    rwa [H.residual_value ⟨p.1,hp⟩ p.2] at h
  refine ⟨hs,fun hp θ ν Y Y' => ?_,fun hp θ ν => ?_,H.residualPair_equation,
    H.residualAngular_equation,fun v θ t ν => ?_,fun {p} hp θ ν => ?_,fun hp θ ν => ?_⟩
  · exact stf_symmetric (P := D.phase) hp (mem_univ θ) (hf hp θ ν) Y Y'
  · exact stf_traceFree (P := D.phase) hp (mem_univ θ) (hs hp θ ν) (hf hp θ ν)
  · refine ⟨(H.residualAngular_domain v θ t ν).memLp,H.residualImage_memLp v θ t ν,
      (H.residualAngular_domain v θ t ν).eq_inverse ?_⟩
    filter_upwards [(H.residualImage_memLp v θ t ν).coeFn_toLp] with y hy
    exact hy.trans (H.residualAngular_equation v θ t ν y).symm
  · obtain ⟨e,h,-,-⟩ := exists_pair (P := D.phase) hp (mem_univ θ)
    have hy := (H.residual_field ⟨p.1,hp⟩).screen p hp θ (mem_univ θ)
    rw [H.residual_value ⟨p.1,hp⟩ p.2] at hy
    have ht := twist_le (P := D.phase) hp (mem_univ θ) h (Y := AngularGeometry.untwo
      (D.residual U p θ)) (theta_pull (P := D.phase) hp (mem_univ θ)) (by
        rwa [AngularGeometry.two_untwo]) (W_screen (P := D.phase) hp (mem_univ θ) ν)
    rwa [AngularGeometry.two_untwo] at ht
  · exact dang_quad_le (P := D.phase) hp (mem_univ θ) ν D.maximal

end Statement

end Curvature.Optical.MassiveShear
