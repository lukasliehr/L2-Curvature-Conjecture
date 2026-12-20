import Curvature.Geometry.InverseMetric
import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Tensor.Bilinear
import Curvature.Tensor.Field

/-!
# Smooth metric tensors and inverse tensors

Lemma 10.15 (`st:geometry:inverse-metric`). The upper and lower tensors are
formed on the actual tangent fibres. The coordinate formulas in this module
hold in every member of the maximal smooth atlas.
-/

open Module Set IsManifold
open scoped Manifold ContDiff

noncomputable section

namespace Curvature

open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι]

theorem SmoothMetric.chart_metric (hg : SmoothMetric 𝓘(ℝ, E) g)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) :
    IsMetricOn (coefficients χ g) χ.target := by
  refine ⟨χ.open_target, (smooth_entries_iff (finBasis ℝ E)).mp
    ((smoothMetric_iff_entries.mp hg).2.2 χ hχ), ?_, ?_⟩
  · intro x hx u v
    obtain ⟨p, hp, rfl⟩ := χ.surjOn hx
    rw [coefficients_apply hχ hp, coefficients_apply hχ hp, hg.symm]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := χ.surjOn hx
    apply Form.invertible_of_injective
    intro u v huv
    apply (differential hχ hp).symm.injective
    apply hg.nondegenerate p
    ext z
    obtain ⟨z, rfl⟩ := (differential hχ hp).symm.surjective z
    rw [← coefficients_apply hχ hp, ← coefficients_apply hχ hp, huv]

/-- Metric coefficients as a genuine covariant tensor field. -/
def Tensor.ofFormField (g : BilinearField 𝓘(ℝ, E) M) : Tensor.Field E M 0 2 := fun p =>
  letI := tangent_finite 𝓘(ℝ, E) p
  Tensor.ofBilinear (g p).toBilinForm

theorem Tensor.inChart_ofFormField (b : Basis ι ℝ E)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (g : BilinearField 𝓘(ℝ, E) M)
    (I : Fin 0 → ι) (J : Fin 2 → ι) {x : E} (hx : x ∈ χ.target) :
    Tensor.inChart b χ (Tensor.ofFormField g) I J x =
      coefficients χ g x (b (J 0)) (b (J 1)) := by
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hx
  letI := tangent_finite 𝓘(ℝ, E) p
  rw [Tensor.inChart_apply b hχ hp, Tensor.components_eq_evaluate, coefficients_apply hχ hp,
    Tensor.ofFormField, Tensor.ofBilinear_apply]
  rfl

theorem Tensor.regularOn_ofFormField_iff (b : Basis ι ℝ E) :
    Tensor.RegularOn b ∞ (Tensor.ofFormField g) univ ↔ SmoothEntries b g := by
  constructor
  · intro hg χ hχ i j
    have hc := hg χ hχ Fin.elim0 ![i, j]
    rw [preimage_univ, inter_univ] at hc
    exact hc.congr fun x hx => (Tensor.inChart_ofFormField b hχ g Fin.elim0 ![i, j] hx).symm
  · intro hg χ hχ I J
    rw [preimage_univ, inter_univ]
    exact (hg χ hχ _ _).congr fun x hx => Tensor.inChart_ofFormField b hχ g I J hx

namespace SmoothMetric

/-- Only the construction chooses a frame, and the formula below eliminates it. -/
def inverseTensorField (hg : SmoothMetric 𝓘(ℝ, E) g) : Tensor.Field E M 2 0 := fun p =>
  Tensor.inverseTensor (coordinateBasis (chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) p)
    (mem_chart_source E p) (finBasis ℝ E)) (hg.flat p)

theorem gram_in_chart (hg : SmoothMetric 𝓘(ℝ, E) g)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source) (b : Basis ι ℝ E) :
    (Matrix.of fun i j => hg.flat p (coordinateBasis hχ hp b i) (coordinateBasis hχ hp b j)) =
      gram (coefficients χ g (χ p)) b := by
  ext i j
  rw [Matrix.of_apply, gram_apply, coefficients_apply hχ hp]
  rfl

theorem inverseTensorField_inChart (hg : SmoothMetric 𝓘(ℝ, E) g)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (b : Basis ι ℝ E)
    (I : Fin 2 → ι) (J : Fin 0 → ι) {x : E} (hx : x ∈ χ.target) :
    Tensor.inChart b χ hg.inverseTensorField I J x =
      (gram (coefficients χ g x) b)⁻¹ (I 0) (I 1) := by
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hx
  rw [Tensor.inChart_apply b hχ hp, inverseTensorField,
    Tensor.inverseTensor_components _ _ _ (hg.symm p), hg.gram_in_chart hχ hp]

theorem smooth_inverseTensorField (hg : SmoothMetric 𝓘(ℝ, E) g) (b : Basis ι ℝ E) :
    Tensor.RegularOn b ∞ hg.inverseTensorField univ := by
  intro χ hχ I J
  rw [preimage_univ, inter_univ]
  exact ((hg.chart_metric hχ).smooth_inverse_entry b (I 0) (I 1)).congr
    fun _ hx => hg.inverseTensorField_inChart hχ b I J hx

variable {r s : ℕ} {U : Set M}

/-- The two index operations as inverse maps on sections, using the same two
slot numbers in both directions. -/
def lowerSlot (hg : SmoothMetric 𝓘(ℝ, E) g) (i : Fin (r + 1)) (j : Fin (s + 1)) :
    Tensor.Field E M (r + 1) s ≃ₗ[ℝ] Tensor.Field E M r (s + 1) :=
  LinearEquiv.piCongrRight fun p => Tensor.lower (hg.flat p) i j

theorem smooth_lowerSlot (hg : SmoothMetric 𝓘(ℝ, E) g) (b : Basis ι ℝ E)
    (i : Fin (r + 1)) (j : Fin (s + 1)) {F : Tensor.Field E M (r + 1) s}
    (hF : Tensor.RegularOn b ∞ F U) : Tensor.RegularOn b ∞ (hg.lowerSlot i j F) U := by
  intro χ hχ I K
  obtain ⟨⟨k, J⟩, rfl⟩ := (Fin.insertNthEquiv (fun _ => ι) j).surjective K
  have hc := (smooth_entries_iff b).mpr (hg.chart_metric hχ).smooth
  refine (ContDiffOn.sum (s := Finset.univ) fun a _ =>
    ((hc k a).mono inter_subset_left).mul
      (hF χ hχ (i.insertNth (α := fun _ => ι) a I) J)).congr ?_
  intro x hx
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hx.1
  simp only [Tensor.inChart_apply b hχ hp, coefficients_apply hχ hp]
  exact Tensor.lower_components _ (hg.flat p) (hg.symm p) i j (F p) I J k

theorem smooth_raiseSlot (hg : SmoothMetric 𝓘(ℝ, E) g) (b : Basis ι ℝ E)
    (i : Fin (r + 1)) (j : Fin (s + 1)) {F : Tensor.Field E M r (s + 1)}
    (hF : Tensor.RegularOn b ∞ F U) : Tensor.RegularOn b ∞ ((hg.lowerSlot i j).symm F) U := by
  intro χ hχ K J
  obtain ⟨⟨k, I⟩, rfl⟩ := (Fin.insertNthEquiv (fun _ => ι) i).surjective K
  refine (ContDiffOn.sum (s := Finset.univ) fun a _ =>
    (((hg.chart_metric hχ).smooth_inverse_entry b k a).mono inter_subset_left).mul
      (hF χ hχ I (j.insertNth (α := fun _ => ι) a J))).congr ?_
  intro x hx
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hx.1
  simp only [Tensor.inChart_apply b hχ hp]
  rw [← hg.gram_in_chart hχ hp b]
  exact Tensor.raise_components _ (hg.flat p) (hg.symm p) i j (F p) I J k

/-- Lemma 10.15. Restriction of the fibrewise equivalence to smooth fields. -/
theorem smooth_lowerSlot_iff (hg : SmoothMetric 𝓘(ℝ, E) g) (b : Basis ι ℝ E)
    (i : Fin (r + 1)) (j : Fin (s + 1)) (F : Tensor.Field E M (r + 1) s) :
    Tensor.RegularOn b ∞ (hg.lowerSlot i j F) U ↔ Tensor.RegularOn b ∞ F U :=
  ⟨fun h => by simpa using hg.smooth_raiseSlot b i j h, hg.smooth_lowerSlot b i j⟩

end SmoothMetric
end Curvature
