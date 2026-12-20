import Curvature.Harmonic.Flatten.Basic
import Curvature.Harmonic.Flat.Local.Affine
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.FDeriv.Affine

/-!
# Euclidean balls and smooth transported charts

Final paragraph of `st:fd019-2:chart-lengths`. A distance identity in
flat coordinates gives a ball chart in the realization. After a global
isometry to Euclidean space, local affine rigidity identifies the
coordinate map and its inverse with smooth maps on open neighbourhoods.
-/

open Filter Metric Set
open scoped ContDiff RealInnerProductSpace Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Flatten

open RicciCoordinates (Mat field)

variable {U : Set X} {G : X → Mat 3}

/-- An affine isometry in flat coordinates gives both smooth germs and
preserves the pullback on every pair of tangent vectors. -/
private theorem smooth_germs {z : X} {r : ℝ} {φ χ : OpenPartialHomeomorph X X}
    (hφ : IsFlatChart G U z r φ) (hs : χ.source = U)
    (hd : ∀ x ∈ φ.source, ∀ y ∈ φ.source, dist (χ x) (χ y) = dist (φ x) (φ y)) :
    ContDiffAt ℝ ∞ χ z ∧ ContDiffAt ℝ ∞ χ.symm (χ z) ∧
      ∀ v w : X, ⟪fderiv ℝ χ z v, fderiv ℝ χ z w⟫ = field G z v w := by
  have hsub : φ.source ⊆ χ.source := hs.symm ▸ hφ.source
  have hiso : Flat.DistOn (χ ∘ φ.symm) (ball 0 r) := by
    rw [← hφ.target]
    intro x hx y hy
    rw [Function.comp_apply, Function.comp_apply,
      hd _ (φ.map_target hx) _ (φ.map_target hy), φ.right_inv hx, φ.right_inv hy]
  obtain ⟨A,hA⟩ := hiso.exists_affine hφ.positive
  have he : EqOn χ (A ∘ φ) φ.source := by
    intro x hx
    have h := hA (show φ x ∈ ball 0 r by rw [← hφ.target]; exact φ.map_source hx)
    rwa [Function.comp_apply,φ.left_inv hx] at h
  have hne := he.eventuallyEq_of_mem (φ.open_source.mem_nhds hφ.center)
  have hc : ContDiffAt ℝ ∞ φ z := hφ.smooth.contDiffAt (φ.open_source.mem_nhds hφ.center)
  have ha (B : X ≃ᵃⁱ[ℝ] X) : ContDiff ℝ ∞ B := B.toAffineIsometry.toContinuousAffineMap.contDiff
  refine ⟨((ha A).contDiffAt.comp z hc).congr_of_eventuallyEq hne, ?_, ?_⟩
  · have hi : EqOn χ.symm (φ.symm ∘ A.symm) (χ '' φ.source) := by
      rintro _ ⟨x,hx,rfl⟩
      rw [χ.left_inv (hsub hx),he hx,Function.comp_apply,Function.comp_apply,
        A.symm_apply_apply,φ.left_inv hx]
    have hz : A.symm (χ z) ∈ φ.target := by
      rw [he hφ.center,Function.comp_apply,A.symm_apply_apply]
      exact φ.map_source hφ.center
    have ho := χ.isOpen_image_of_subset_source φ.open_source hsub
    exact ((hφ.inverse.contDiffAt (φ.open_target.mem_nhds hz)).comp (χ z)
      (ha A.symm).contDiffAt).congr_of_eventuallyEq
        (hi.eventuallyEq_of_mem (ho.mem_nhds ⟨z,hφ.center,rfl⟩))
  · intro v w
    have hA' : HasFDerivAt A A.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
        (φ z) := A.toAffineIsometry.toContinuousAffineMap.hasFDerivAt
    have hχ := (hA'.comp z (hc.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hne
    rw [hχ.fderiv]
    exact (A.linearIsometryEquiv.inner_map_map _ _).trans (hφ.pullback z hφ.center v w)

variable {Y : Type*} [MetricSpace Y] {F : X → Y} {ψ : OpenPartialHomeomorph X Y}
    (hs : ψ.source = U) (he : EqOn F ψ U)
    (hf : ∀ z ∈ U, ∃ (r : ℝ) (φ : OpenPartialHomeomorph X X),
      IsFlatChart G U z r φ ∧
        ∀ x ∈ φ.source, ∀ y ∈ φ.source, dist (F x) (F y) = dist (φ x) (φ y))

include hs he hf

/-- Shrink the metric ball so that it lies in the image of the flat
coordinate neighbourhood and its radius fits inside the chart target. -/
theorem chart_at (z : X) (hz : z ∈ U) :
    ∃ ρ > 0, ∃ f : Y → X, f (F z) = 0 ∧ Flat.DistOn f (ball (F z) ρ) ∧
      SurjOn f (ball (F z) ρ) (ball 0 ρ) := by
  obtain ⟨r,φ,hφ,hd⟩ := hf z hz
  have hsub : φ.source ⊆ ψ.source := hs.symm ▸ hφ.source
  have ho := ψ.isOpen_image_of_subset_source φ.open_source hsub
  obtain ⟨t,ht,ht'⟩ := Metric.isOpen_iff.mp ho (F z) ⟨z,hφ.center,(he hz).symm⟩
  let f := φ ∘ ψ.symm
  have h (x) (hx : x ∈ φ.source) : f (F x) = φ x := by
    change φ (ψ.symm (F x)) = _
    rw [he (hφ.source hx),ψ.left_inv (hsub hx)]
  have hpre (y) (hy : y ∈ ball (F z) (min t r)) : ∃ x ∈ φ.source, F x = y := by
    obtain ⟨x,hx,hxy⟩ := ht' (ball_subset_ball (min_le_left _ _) hy)
    exact ⟨x,hx,(he (hφ.source hx)).trans hxy⟩
  refine ⟨min t r,lt_min ht hφ.positive,f,(h z hφ.center).trans hφ.centered,?_,?_⟩
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := hpre x hx
    obtain ⟨v,hv,rfl⟩ := hpre y hy
    rw [h u hu,h v hv,hd u hu v hv]
  · intro y hy
    have hy' : y ∈ φ.target := by
      rw [hφ.target]
      exact ball_subset_ball (min_le_right _ _) hy
    obtain ⟨x,hx,rfl⟩ := φ.surjOn hy'
    refine ⟨F x,?_,h x hx⟩
    rwa [mem_ball,hd _ hx _ hφ.center,hφ.centered]

/-- Postcomposition by the given surjective isometry produces a smooth
diffeomorphism on the entire original source. -/
theorem smooth_image (H : Y ≃ᵢ X) :
    ∃ χ : OpenPartialHomeomorph X X, χ.source = U ∧ EqOn χ (H ∘ F) U ∧
      ContDiffOn ℝ ∞ χ U ∧ ContDiffOn ℝ ∞ χ.symm χ.target ∧
      ∀ x ∈ U, ∀ v w : X, ⟪fderiv ℝ χ x v, fderiv ℝ χ x w⟫ = field G x v w := by
  let χ := ψ.transHomeomorph H.toHomeomorph
  have hχ : χ.source = U := hs
  have he' : EqOn χ (H ∘ F) U := fun _ hx => congrArg H (he hx).symm
  have h (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ χ z ∧ ContDiffAt ℝ ∞ χ.symm (χ z) ∧
      ∀ v w : X, ⟪fderiv ℝ χ z v, fderiv ℝ χ z w⟫ = field G z v w := by
    obtain ⟨r,φ,hφ,hd⟩ := hf z hz
    refine smooth_germs hφ hχ fun x hx y hy => ?_
    rw [he' (hφ.source hx),he' (hφ.source hy),Function.comp_apply,Function.comp_apply,
      H.dist_eq,hd x hx y hy]
  refine ⟨χ,hχ,he',fun z hz => (h z hz).1.contDiffWithinAt,?_,fun z hz => (h z hz).2.2⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  exact (h x (hχ ▸ hx)).2.1.contDiffWithinAt

end Curvature.Harmonic.Flatten
