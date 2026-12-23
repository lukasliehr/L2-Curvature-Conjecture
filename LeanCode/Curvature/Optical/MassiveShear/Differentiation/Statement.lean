import Curvature.Optical.MassiveShear.Differentiation.Commuted
import Curvature.Optical.MassiveShear.Differentiation.OpticalComponents

/-!
# First moments on moving cuts

This is `st:a19-massive-shear:differentiation`. The source `F_τ = (0,2^{-1/2}d_Pτ)` is square
integrable on every cut. The solutions `U = (D+i)⁻¹F_τ` have a unique continuous representative
`(X,V)` on the slab, given by the real fields `X` and `Z = iV`, which has continuous spatial and
angular derivatives of all orders up to the time caps. `D_{bN}U`, `D_ωU` and `D_ωχ̂` belong to
`H¹(P)` and `(D+i)D_{bN}U = D_{bN}F_τ - [D_{bN},D]U`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Heat.Parameter (Time)
open IsManifold (maximalAtlas)
open Massive (W₂ block₂ Area shift)
open Parabolic (SpatialRegular)
open PhaseSlab (chiHat)
open Sharp (X)
open Sobolev (L2Class)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

section Terms

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) (v : ℝ) (θ : Sphere) (t : Time S)

/-- The components along a cut of `D_{bN}U` for `U = (X,V)` and `Z = iV`. Only the values of the
fields at the time `t` enter. -/
def Prepared.radialU : X → W₂ := (D.sheet v θ t).skew
  (fun p => radialD D.phase (D.at U t) p θ) fun p => radialD D.phase (D.at Z t) p θ

/-- The components along a cut of the angular derivative `D_ωU` at fixed points of the slab. -/
def Prepared.angularU (ν : TangentSpace 𝓘(ℝ,X) θ) : X → W₂ := (D.sheet v θ t).skew
  (fun p => D.phase.dang p (U p) θ ν) fun p => D.phase.dang p (Z p) θ ν

/-- The components along a cut of `(D_ωχ̂,0)`. -/
def Prepared.angularShear (ν : TangentSpace 𝓘(ℝ,X) θ) : X → W₂ := (D.sheet v θ t).skew
  (fun p => D.phase.dang p (fun θ => AngularGeometry.two (chiHat D.phase p θ)) θ ν) fun _ => 0

/-- The components along a cut of `D_{bN}F_τ`. -/
def Prepared.radialSource (y : X) : W₂ :=
  (D.sheet v θ t).pair 0 (radialD D.phase D.sourceT ((D.sheet v θ t).Φ y) θ) y

/-- The components along a cut of the commutator `[D_{bN},D]U`. -/
def Prepared.radialCommuted (y : X) : W₂ :=
  (D.sheet v θ t).imagePair (D.radialBracket (D.at U t) (D.at Z t) ((D.sheet v θ t).Φ y) θ).1
    (D.radialBracket (D.at U t) (D.at Z t) ((D.sheet v θ t).Φ y) θ).2 y

end Terms

section Domain

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (v : ℝ) (θ : Sphere)
    (t : Time S)
include H

theorem Prepared.Split.radialU_domain : D.InDomain v θ t (D.radialU U Z v θ t) :=
  H.radial_domain v θ t

theorem Prepared.Split.angularU_domain (ν : TangentSpace 𝓘(ℝ,X) θ) :
    D.InDomain v θ t (D.angularU U Z v θ t ν) := by
  have h₁ (y : X) : D.at U t ((D.sheet v θ t).Φ y) = U ((D.sheet v θ t).Φ y) :=
    funext fun θ' => (H.at_value t ((D.sheet v θ t).κ y) θ').1
  have h₂ (y : X) : D.at Z t ((D.sheet v θ t).Φ y) = Z ((D.sheet v θ t).Φ y) :=
    funext fun θ' => (H.at_value t ((D.sheet v θ t).κ y) θ').2
  have he : D.angularU U Z v θ t ν = (D.sheet v θ t).skew
      (fun p => D.phase.dang p (D.at U t p) θ ν) fun p => D.phase.dang p (D.at Z t p) θ ν := by
    funext y
    rw [Prepared.angularU,Sheet.skew,Sheet.skew,h₁,h₂]
  rw [he]
  exact H.angular_domain v θ t ν

omit H in
theorem Prepared.angularShear_domain (ν : TangentSpace 𝓘(ℝ,X) θ) :
    D.InDomain v θ t (D.angularShear v θ t ν) := D.shear_domain v θ t ν

/-- `(D+i)D_{bN}U = D_{bN}F_τ - [D_{bN},D]U` at every point of a cut. -/
theorem Prepared.Split.radialU_equation (y : X) :
    shifted (D.cut v θ t) (D.radialU U Z v θ t) y =
      D.radialSource v θ t y - D.radialCommuted U Z v θ t y := by
  have h₁ := H.shifted_radial v θ t y
  have h₂ : D.radialSource v θ t y =
      (D.sheet v θ t).pair 0 (radialD D.phase D.sourceT ((D.sheet v θ t).Φ y) θ) y := rfl
  have h₃ : D.radialCommuted U Z v θ t y = (D.sheet v θ t).imagePair
      (D.radialBracket (D.at U t) (D.at Z t) ((D.sheet v θ t).Φ y) θ).1
      (D.radialBracket (D.at U t) (D.at Z t) ((D.sheet v θ t).Φ y) θ).2 y := rfl
  rw [h₂,h₃]
  exact h₁

omit H in
theorem Prepared.radialSource_memLp :
    MemLp (D.radialSource v θ t) 2 (D.cut v θ t).area := (D.source_squares v θ t).1.covector_memLp

/-- The commutator term is square integrable, by subtraction. -/
theorem Prepared.Split.radialCommuted_memLp :
    MemLp (D.radialCommuted U Z v θ t) 2 (D.cut v θ t).area := by
  have h₁ := (D.radialSource_memLp v θ t).sub (H.radialU_domain v θ t).shifted_memLp
  refine h₁.ae_eq (.of_forall fun y => ?_)
  rw [Pi.sub_apply,H.radialU_equation v θ t y,sub_sub_cancel]

end Domain

section Statement

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}

/-- The assertions on the pair of real fields `U = X` and `Z = iV`. On every cut they represent
`(D+i)⁻¹F_τ`. They are continuous in `(t,x,ω)` with all derivatives in `(x,ω)`. Their components in
the optical frame of a patch are bounded and belong to every `H^m`. The block equation holds
pointwise, the three derivatives belong to `H¹(P)`, and `D_{bN}U` solves the differentiated
equation in area `L²`. -/
structure Prepared.FirstMoments (D : Prepared K T prof S h η)
    (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) : Prop where
  split : D.Split U Z
  slice (t : Time S) : D.phase.SliceField t.val (fun x θ => U (t.val,x) θ) ∧
    D.phase.SliceField t.val fun x θ => Z (t.val,x) θ
  regular (ψ : OpenPartialHomeomorph Sphere X) (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,X) ∞ Sphere) :
    SpatialRegular ⊤ (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target))
        (fun z => U (z.1,z.2.1) (ψ.symm z.2.2)) ∧
      SpatialRegular ⊤ (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target))
        fun z => Z (z.1,z.2.1) (ψ.symm z.2.2)
  optical (P : Patch) (t : Time S) (v : ℝ) (ϑ : X) (hϑ : ϑ ∈ P.W) :
    let w : X → W₂ := (D.exterior.sheet P D.coordinates t.property v hϑ).skew
      (fun p => U p (P.ang ϑ)) fun p => Z p (P.ang ϑ)
    ContDiff ℝ ∞ w ∧ (∃ C : ℝ, ∀ y, ‖w y‖ ≤ C) ∧ ∃ f : L2Class 2 W₂, f =ᵐ[volume] w ∧
      ∀ m : ℕ, f ∈ range (Sobolev.Hs.physical (d := 2) (E := W₂) (Nat.cast_nonneg m))
  equation (v : ℝ) (θ : Sphere) (t : Time S) (y : X) :
    shifted (D.cut v θ t) (fun y => D.components v θ U Z (t.val,y)) y = D.source v θ (t.val,y)
  radial (v : ℝ) (θ : Sphere) (t : Time S) :
    ∃ h : MemLp (D.radialU U Z v θ t) 2 (D.cut v θ t).area, h.toLp _ ∈ block₂.H1 (D.cut v θ t)
  angular (v : ℝ) (θ : Sphere) (t : Time S) (ν : TangentSpace 𝓘(ℝ,X) θ) :
    ∃ h : MemLp (D.angularU U Z v θ t ν) 2 (D.cut v θ t).area,
      h.toLp _ ∈ block₂.H1 (D.cut v θ t)
  shear (v : ℝ) (θ : Sphere) (t : Time S) (ν : TangentSpace 𝓘(ℝ,X) θ) :
    ∃ h : MemLp (D.angularShear v θ t ν) 2 (D.cut v θ t).area,
      h.toLp _ ∈ block₂.H1 (D.cut v θ t)
  radial_equation (v : ℝ) (θ : Sphere) (t : Time S) :
    ∃ (h₁ : MemLp (D.radialU U Z v θ t) 2 (D.cut v θ t).area)
      (h₂ : MemLp (D.radialSource v θ t) 2 (D.cut v θ t).area)
      (h₃ : MemLp (D.radialCommuted U Z v θ t) 2 (D.cut v θ t).area),
        (h₁.toLp _,h₂.toLp _ - h₃.toLp _) ∈
          (shift (block₂.core (D.cut v θ t)).closure Complex.I).graph

/-- Every pair of fields representing `(D+i)⁻¹F_τ` on the cuts has the asserted properties. -/
theorem Prepared.Split.firstMoments {D : Prepared K T prof S h η}
    {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) :
    D.FirstMoments U Z where
  split := H
  slice t := H.sliceField t.property
  regular _ hψ := H.spatialRegular hψ
  optical P t v _ hϑ := H.optical_components P t v hϑ
  equation := H.equation
  radial v θ t := ⟨(H.radialU_domain v θ t).memLp,(H.radialU_domain v θ t).mem_H1⟩
  angular v θ t ν := ⟨(H.angularU_domain v θ t ν).memLp,(H.angularU_domain v θ t ν).mem_H1⟩
  shear v θ t ν := ⟨(D.angularShear_domain v θ t ν).memLp,(D.angularShear_domain v θ t ν).mem_H1⟩
  radial_equation v θ t := by
    refine ⟨(H.radialU_domain v θ t).memLp,D.radialSource_memLp v θ t,H.radialCommuted_memLp v θ t,
      (H.radialU_domain v θ t).solves ?_⟩
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [(D.radialSource_memLp v θ t).coeFn_toLp,
      (H.radialCommuted_memLp v θ t).coeFn_toLp] with y h₂ h₃
    exact (congrArg₂ (· - ·) h₂ h₃).trans (H.radialU_equation v θ t y).symm

/-- `st:a19-massive-shear:differentiation`. The source is square integrable on every cut and the
solutions `(D+i)⁻¹F_τ` have a unique representative by real fields on the slab, which is continuous
with all spatial and angular derivatives and has the properties `FirstMoments`. -/
theorem Prepared.differentiation (D : Prepared K T prof S h η) :
    (∀ v θ (t : Time S), MemLp (fun y => D.source v θ (t.val,y)) 2 (D.cut v θ t).area) ∧
    ∃ (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
      (Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ), D.FirstMoments U Z ∧
        ∀ U' Z', D.Split U' Z' → ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ,
          U' p θ = U p θ ∧ Z' p θ = Z p θ :=
  ⟨D.source_memLp,D.splitX,D.splitZ,D.split.firstMoments,
    fun _ _ H _ hp θ => H.unique D.split hp θ⟩

end Statement

end Curvature.Optical.MassiveShear
