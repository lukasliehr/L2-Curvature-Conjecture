import Curvature.Showcase.Coordinates.Chart
import Curvature.Showcase.Data.Metric
import Curvature.Showcase.Spacetime.Push
import Curvature.Showcase.Spacetime.SmoothProduct

/-!
# The spacetime metric of the showcase on a patch of the normal product

If a normal parametrization with a smooth clock represents the fields `n, γ, κ`, then near every
point of `[0,T] × φ.target` the matrix `spacetimeMetric n γ T φ` consists of the components of the
form field of a patch in the basis `∂_t, ∂₁, ∂₂, ∂₃`. The form field is smooth on an open set, which
contains a neighbourhood of the point on both sides of an included time face.
-/

open Set Filter MeasureTheory Module Manifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

/-- The basis `∂_t, ∂₁, ∂₂, ∂₃` of the coordinate space of the spacetime. -/
def productBasis : Basis (Fin 1 ⊕ Fin 3) ℝ (ℝ × E3) :=
  (Basis.singleton (Fin 1) ℝ).prod Initial.basis

theorem productBasis_inl (i : Fin 1) : productBasis (Sum.inl i) = (1, 0) := by
  simp [productBasis]

theorem productBasis_inr (i : Fin 3) :
    productBasis (Sum.inr i) = (0, EuclideanSpace.single i 1) := by
  simp [productBasis, Initial.basis]

section Represents

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {T : ℝ}
    {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}
    {φ : OpenPartialHomeomorph S E3}

theorem spacetimeMetric_basis (i : Fin 1 ⊕ Fin 3) :
    (spacetimeMetric n γ T φ).e i = productBasis i := by
  rcases i with i | i
  · exact (productBasis_inl i).symm
  · exact (productBasis_inr i).symm

/-- The coordinates `[0,T] × φ.target` have unique derivatives, also at the two caps. -/
theorem spacetimeMetric_unique (hT : 0 < T) :
    UniqueDiffOn ℝ (spacetimeMetric n γ T φ).U :=
  (uniqueDiffOn_Icc hT).prod φ.open_target.uniqueDiffOn

namespace Represents
variable (R : Represents h P T n γ κ)
include R

theorem mem_carrier {s : ℝ} (hs : s ∈ Icc 0 T) : s ∈ J.carrier := R.carrier ▸ hs

/-- The components of the spacetime metric are those of the form field of a patch. -/
theorem entries (C : NormalLapse.Patch I g J t F φ) {y : ℝ × E3}
    (hy : y ∈ (spacetimeMetric n γ T φ).U ∩ C.W) (i j : Fin 1 ⊕ Fin 3) :
    (spacetimeMetric n γ T φ).g y i j = C.B y (productBasis i) (productBasis j) := by
  obtain ⟨s, y⟩ := y
  obtain ⟨⟨hs, hy⟩, hW⟩ := hy
  obtain ⟨x, hx, rfl⟩ := φ.surjOn hy
  have hn : C.n (s, φ x) = n s (φ.symm (φ x)) := by
    rw [φ.left_inv hx, C.lapse s (R.mem_carrier hs) x hx hW, ← R.lapse s hs x]
    rfl
  have hh : C.h (s, φ x) = Atlas.coefficients φ (γ s).inner (φ x) := by
    rw [C.spatial s (R.mem_carrier hs) x hx hW, ← R.metric s hs]
    rfl
  rw [C.block.block _ hW, hn, hh]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [productBasis_inl, productBasis_inr, map_zero, zero_apply]
  · simp [spacetimeMetric]
  · simp [spacetimeMetric]
  · simp [spacetimeMetric]
  · have hc := comp_apply (γ s).inner φ (φ x) i j
    simp only [Initial.basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at hc
    simp [spacetimeMetric, hc]

/-- The spacetime metric is expressed by the form field of a patch. -/
theorem expresses (hT : 0 < T) (C : NormalLapse.Patch I g J t F φ) :
    (spacetimeMetric n γ T φ).Expresses productBasis C.B C.W :=
  .of_unique C.block.ambient (spacetimeMetric_unique hT) spacetimeMetric_basis
    fun _ hy => R.entries C hy

/-- Every point of the coordinate domain, also on a cap, lies in a patch. -/
theorem exists_patch [T2Space M] [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    (ht : SmoothScalar I t)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘₃ ∞ S)
    {s : ℝ} (hs : s ∈ Icc 0 T) {x : S} (hx : x ∈ φ.source) :
    ∃ C : NormalLapse.Patch I g J t F φ, (s, φ x) ∈ C.W :=
  (P.smooth_of_clock h ht).1.patch hφ (R.mem_carrier hs) hx

end Represents
end Represents
end Curvature.Showcase
