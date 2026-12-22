import Curvature.Optical.AngularGeometry.PhaseFields
import Curvature.Optical.AngularGeometry.Screen

/-!
# Smooth fields of the point and the angle

For `st:fm114-1:geometry`. The angular derivative at a fixed spacetime point has values in the
fixed fibre, so it is the ordinary derivative of a map from the angles to a vector space. A field
is described by its components in all product charts. The components of the covariant derivative,
of the projection and of the angular derivative are those of the chart calculus.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)
open NormalSlab

section Angular

variable (G : Type*) {A F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A]
    [ChartedSpace G A] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative `d_ω f` at the angle `θ` in the direction `ϑ`, for a function of the angle with
values in a fixed vector space. -/
def angular (f : A → F) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) : F :=
  (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,F) f θ : G →L[ℝ] F) ϑ

variable {G} {ψ : OpenPartialHomeomorph A G} {θ : A} {O : Set A}

/-- The components of an angular direction in a chart. -/
def turn (ψ : OpenPartialHomeomorph A G) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) : G :=
  (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,G) ψ θ : G →L[ℝ] G) ϑ

theorem turn_preferred [IsManifold 𝓘(ℝ,G) ∞ A] (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) :
    turn (chartAt G θ) θ ϑ = ϑ := by
  have h : (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,G) (chartAt G θ) θ : G →L[ℝ] G) =
      tangentCoordChange 𝓘(ℝ,G) θ θ θ :=
    mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ,G)) (mem_chart_source G θ)
  rw [turn,h]
  exact tangentCoordChange_self (by simp)

/-- The angular derivative in a chart of the angles. -/
theorem angular_chart (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A) (hO : IsOpen O) (hθ : θ ∈ ψ.source ∩ O)
    {f : A → F} {f' : G → F} {D : G →L[ℝ] F} (hf : HasFDerivAt f' D (ψ θ))
    (he : ∀ θ' ∈ ψ.source ∩ O, f θ' = f' (ψ θ')) (ϑ : TangentSpace 𝓘(ℝ,G) θ) :
    angular G f θ ϑ = D (turn ψ θ ϑ) := by
  have h₁ : HasMFDerivAt 𝓘(ℝ,G) 𝓘(ℝ,G) ψ θ (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,G) ψ θ) :=
    ((contMDiffAt_of_mem_maximalAtlas hψ hθ.1).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ := hf.hasMFDerivAt.comp θ h₁
  have h₃ : f =ᶠ[𝓝 θ] f' ∘ ψ := by
    filter_upwards [(ψ.open_source.inter hO).mem_nhds hθ] with w hw using he w hw
  rw [angular,(h₂.congr_of_eventuallyEq h₃).mfderiv]
  rfl

end Angular

namespace PositivePhase

variable {J : Time.Domain} {E M G A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)
    {ψ : OpenPartialHomeomorph A G} (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A) {θ : A} {r : ℕ}

/-- Functions of the coordinates of the point and the angle, one for each spatial chart. -/
abbrev Components (E M G F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] :=
  ∀ ⦃χ : OpenPartialHomeomorph M E⦄, χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M → (ℝ × E) × G → F

/-- The function `f` of the point has the smooth expressions `f'` at the angle `θ`. -/
structure Scalar (θ : A) (f : ℝ × M → F) (f' : Components E M G F) : Prop where
  smooth : ∀ χ (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M), (P.optics hχ hψ).Smooth (f' hχ)
  value : ∀ χ (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (p : ℝ × M), p.1 ∈ J.carrier → p.2 ∈ χ.source →
    f p = f' hχ (coords χ p,ψ θ)

/-- The vector field `Y` has the smooth components `Y'` at the angle `θ`. -/
structure Vector (θ : A) (Y : ℝ × M → ℝ × E) (Y' : Components E M G (ℝ × E)) : Prop where
  smooth : ∀ χ (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M), (P.optics hχ hψ).Smooth (Y' hχ)
  value : ∀ χ (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (p : ℝ × M), p.1 ∈ J.carrier → p.2 ∈ χ.source →
    frame χ p (Y p) = Y' hχ (coords χ p,ψ θ)

/-- The covariant tensor field `T` has the smooth components `T'` at the angle `θ`. -/
structure Tensor (θ : A) (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ)
    (T' : Components E M G ((ℝ × E) [×r]→L[ℝ] ℝ)) : Prop where
  smooth : ∀ χ (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M), (P.optics hχ hψ).Smooth (T' hχ)
  value : ∀ χ (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (p : ℝ × M), p.1 ∈ J.carrier → p.2 ∈ χ.source →
    T p = pull (frame χ p) (T' hχ (coords χ p,ψ θ))

variable {P hψ} {f : ℝ × M → F} {f' : Components E M G F} {X Y : ℝ × M → ℝ × E}
    {X' Y' : Components E M G (ℝ × E)} {T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ}
    {T' : Components E M G ((ℝ × E) [×r]→L[ℝ] ℝ)}

section Rules

variable (hθ : θ ∈ ψ.source ∩ O)
include hθ

theorem Scalar.regular (h : P.Scalar hψ θ f f') : SmoothFunction J E f := fun χ hχ =>
  (P.at_angle hχ hψ hθ (h.smooth χ hχ)).congr fun z hz => by
    obtain ⟨p,hp,hx,rfl⟩ := region_point hz
    rw [coord_apply hx,h.value χ hχ p hp hx]

theorem Vector.regular (h : P.Vector hψ θ Y Y') : SmoothVector J Y := fun χ hχ =>
  (P.at_angle hχ hψ hθ (h.smooth χ hχ)).congr fun z hz => by
    obtain ⟨p,hp,hx,rfl⟩ := region_point hz
    rw [rep_coords hx,h.value χ hχ p hp hx]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] hθ in
theorem pull_inverse {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {p : ℝ × M} (hx : p.2 ∈ χ.source) (S : (ℝ × E) [×r]→L[ℝ] ℝ) :
    pull (frame χ p).inverse (pull (frame χ p) S) = S := by
  ext m
  simp only [pull_apply,frame_inverse hχ hx]

theorem Tensor.regular (h : P.Tensor hψ θ T T') : SmoothTensor J T := fun χ hχ =>
  (P.at_angle hχ hψ hθ (h.smooth χ hχ)).congr fun z hz => by
    obtain ⟨p,hp,hx,rfl⟩ := region_point hz
    rw [repT_coords hx,h.value χ hχ p hp hx,pull_inverse hχ hx]

/-- The derivative of a function along a vector. -/
theorem Scalar.diff_value (h : P.Scalar hψ θ f f') {χ : OpenPartialHomeomorph M E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {p : ℝ × M} (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source)
    (Z : ℝ × E) : diff J f p Z =
      (P.optics hχ hψ).D (f' hχ) (coords χ p,ψ θ) (frame χ p Z) := by
  have hr : EqOn (coord χ f) (fun z => f' hχ (z,ψ θ)) (region J χ) := fun z hz => by
    obtain ⟨q,hq,hy,rfl⟩ := region_point hz
    rw [coord_apply hy,h.value χ hχ q hq hy]
  have hz : coords χ p ∈ region J χ := mem_region.mpr ⟨hp,χ.map_source hx⟩
  rw [D.diff_chart (h.regular hθ) hχ hp hx,(region_near hr hz).fderivWithin_eq (hr hz)]
  rfl

/-- The covariant derivative of a vector field along a vector. -/
theorem Vector.cov_value (h : P.Vector hψ θ Y Y') {χ : OpenPartialHomeomorph M E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {p : ℝ × M} (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source)
    (Z : ℝ × E) : frame χ p (D.cov p Y Z) =
      (P.optics hχ hψ).cov (Y' hχ) (coords χ p,ψ θ) (frame χ p Z) := by
  have hr : EqOn (rep χ Y) (fun z => Y' hχ (z,ψ θ)) (region J χ) := fun z hz => by
    obtain ⟨q,hq,hy,rfl⟩ := region_point hz
    rw [rep_coords hy,h.value χ hχ q hq hy]
  rw [D.cov_chart (h.regular hθ) hχ hp hx,
    covIn_congr D hr (mem_region.mpr ⟨hp,χ.map_source hx⟩)]
  rfl

/-- The covariant derivative of a tensor field along a vector. -/
theorem Tensor.covT_value (h : P.Tensor hψ θ T T') {χ : OpenPartialHomeomorph M E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {p : ℝ × M} (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source)
    (Z : ℝ × E) : D.covT p T Z = pull (frame χ p)
      ((P.optics hχ hψ).covT (T' hχ) (coords χ p,ψ θ) (frame χ p Z)) := by
  have hr : EqOn (repT χ T) (fun z => T' hχ (z,ψ θ)) (region J χ) := fun z hz => by
    obtain ⟨q,hq,hy,rfl⟩ := region_point hz
    rw [repT_coords hy,h.value χ hχ q hq hy,pull_inverse hχ hy]
  ext m
  rw [D.covT_chart (h.regular hθ) hχ hp hx,
    covTIn_congr D hr (mem_region.mpr ⟨hp,χ.map_source hx⟩)]
  rfl

theorem Scalar.diff (h : P.Scalar hψ θ f f') (hX : P.Vector hψ θ X X') :
    P.Scalar hψ θ (fun p => NormalSlab.diff J f p (X p))
      (fun _ hχ q => (P.optics hχ hψ).D (f' hχ) q (X' hχ q)) where
  smooth χ hχ := (Patch.Smooth.D (h.smooth χ hχ)).apply (hX.smooth χ hχ)
  value χ hχ p hp hx := by rw [h.diff_value hθ hχ hp hx,hX.value χ hχ p hp hx]

theorem Vector.cov (h : P.Vector hψ θ Y Y') (hX : P.Vector hψ θ X X') :
    P.Vector hψ θ (fun p => D.cov p Y (X p))
      (fun _ hχ q => (P.optics hχ hψ).cov (Y' hχ) q (X' hχ q)) where
  smooth χ hχ := by
    letI := FiniteDimensional.complete ℝ (ℝ × E)
    exact ((P.optics hχ hψ).toLocalMetric.smooth_cov (h.smooth χ hχ)).apply (hX.smooth χ hχ)
  value χ hχ p hp hx := by rw [h.cov_value hθ hχ hp hx,hX.value χ hχ p hp hx]

theorem Tensor.covT (h : P.Tensor hψ θ T T') (hX : P.Vector hψ θ X X') :
    P.Tensor hψ θ (fun p => D.covT p T (X p))
      (fun _ hχ q => (P.optics hχ hψ).covT (T' hχ) q (X' hχ q)) where
  smooth χ hχ := by
    letI := FiniteDimensional.complete ℝ (ℝ × E)
    exact (LocalMetric.smooth_covT (P := (P.optics hχ hψ).toLocalMetric) (h.smooth χ hχ)).apply
      (hX.smooth χ hχ)
  value χ hχ p hp hx := by rw [h.covT_value hθ hχ hp hx,hX.value χ hχ p hp hx]

end Rules

section Direction

/-- The angular derivative of a function field. -/
theorem Scalar.angular {f : ℝ × M → A → F}
    (h : ∀ θ ∈ ψ.source ∩ O, P.Scalar hψ θ (fun p => f p θ) f') (hθ : θ ∈ ψ.source ∩ O)
    (ϑ : TangentSpace 𝓘(ℝ,G) θ) : P.Scalar hψ θ (fun p => angular G (f p) θ ϑ)
      (fun _ hχ => dot (turn ψ θ ϑ) (f' hχ)) where
  smooth χ hχ := ((h θ hθ).smooth χ hχ).dot _
  value χ hχ p hp hx :=
    angular_chart hψ P.isOpen hθ
      (((h θ hθ).smooth χ hχ).angle (P.mem_chart hp hx hθ)).differentiableAt.hasFDerivAt
      (fun θ' hθ' => (h θ' hθ').value χ hχ p hp hx) ϑ

/-- The angular derivative of a vector field. -/
theorem Vector.angular {Y : ℝ × M → A → ℝ × E}
    (h : ∀ θ ∈ ψ.source ∩ O, P.Vector hψ θ (fun p => Y p θ) Y') (hθ : θ ∈ ψ.source ∩ O)
    (ϑ : TangentSpace 𝓘(ℝ,G) θ) : P.Vector hψ θ (fun p => angular G (Y p) θ ϑ)
      (fun _ hχ => dot (turn ψ θ ϑ) (Y' hχ)) where
  smooth χ hχ := ((h θ hθ).smooth χ hχ).dot _
  value χ hχ p hp hx := by
    have hd := (((h θ hθ).smooth χ hχ).angle (P.mem_chart hp hx hθ)).differentiableAt.hasFDerivAt
    have he := angular_chart hψ P.isOpen hθ ((frame χ p).inverse.hasFDerivAt.comp (ψ θ) hd)
      (f := Y p) (fun θ' hθ' => by
        change _ = (frame χ p).inverse (Y' hχ (coords χ p,ψ θ'))
        rw [← (h θ' hθ').value χ hχ p hp hx,inverse_frame hχ hx]) ϑ
    rw [he]
    exact frame_inverse hχ hx _

/-- Pulling back is a continuous linear operation. -/
def pullL (B : (ℝ × E) →L[ℝ] ℝ × E) :
    ((ℝ × E) [×r]→L[ℝ] ℝ) →L[ℝ] (ℝ × E) [×r]→L[ℝ] ℝ :=
  ContinuousMultilinearMap.compContinuousLinearMapL fun _ => B

/-- The angular derivative of a tensor field. -/
theorem Tensor.angular {T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ}
    (h : ∀ θ ∈ ψ.source ∩ O, P.Tensor hψ θ (fun p => T p θ) T') (hθ : θ ∈ ψ.source ∩ O)
    (ϑ : TangentSpace 𝓘(ℝ,G) θ) : P.Tensor hψ θ (fun p => angular G (T p) θ ϑ)
      (fun _ hχ => dot (turn ψ θ ϑ) (T' hχ)) where
  smooth χ hχ := ((h θ hθ).smooth χ hχ).dot _
  value χ hχ p hp hx := by
    have hd := (((h θ hθ).smooth χ hχ).angle (P.mem_chart hp hx hθ)).differentiableAt.hasFDerivAt
    exact angular_chart hψ P.isOpen hθ ((pullL (r := r) (frame χ p)).hasFDerivAt.comp (ψ θ) hd)
      (f := T p) (fun θ' hθ' => (h θ' hθ').value χ hχ p hp hx) ϑ

end Direction

end PositivePhase
end Curvature.Optical.AngularGeometry
