import Curvature.Introduction.Development.Atlas
import Curvature.Green.EndCores

/-!
# Uniform metric comparison on an atlas window

Lemma `st:fd208-1:window-metric`. Bound the sum of the two full exterior
norms on the compact set of times. For each requested accuracy a single
radius then works simultaneously in all the slice charts.
-/

open Filter Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Temporal.Space.EndAtlas

open Harmonic (X metricMatrix metric_quadratic)
open Weighted (MemWeighted exterior weightedNorm weight norm_le_weight weight_pos)
open Weighted.ExteriorMetric (constant constant_pos pointwise norm_deviation)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)]
    [IsManifold I ∞ M] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {h : Space I g J t} {U B : Set J} {A : h.EndAtlas U}

def endNorm (A : h.EndAtlas U) (s : U) : ℝ :=
  (weightedNorm (exterior 1) 2 (-1/2) (A.metricArray s)).toReal +
    (weightedNorm (exterior 1) 1 (-3/2) (A.secondArray s)).toReal

theorem WeightedContinuous.continuous_endNorm (w : A.WeightedContinuous) :
    Continuous A.endNorm := by
  have hc := w.continuous.fst.norm.add w.continuous.snd.norm
  simp only [MemWeighted.norm_toHs] at hc
  exact hc

theorem WeightedContinuous.bound (w : A.WeightedContinuous) (hb : B ⊆ U) (hc : IsCompact B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : B, A.endNorm (Set.inclusion hb s) ≤ C := by
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hc
  have hf := w.continuous_endNorm.comp (continuous_inclusion hb)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max 0 C, le_max_left _ _, fun s =>
    (le_abs_self _).trans ((hC s (mem_univ _)).trans (le_max_right _ _))⟩

private theorem metric_error (w : A.WeightedContinuous) (s : U)
    {C η : ℝ} (hC : A.endNorm s ≤ C) (hη : 0 < η) (hη' : η < 1 / 2)
    {y : X} (hy : y ∈ exterior (max 2 ((constant * C / (2 * η - η ^ 2)) ^ 2))) :
    ‖A.metricArray s y‖ ≤ 2 * η - η ^ 2 := by
  have hδ : 0 < 2 * η - η ^ 2 := by nlinarith
  have h1 : y ∈ exterior 1 := lt_trans (by norm_num : (1:ℝ) < 2)
    ((le_max_left _ _).trans_lt hy)
  have he := pointwise le_rfl (A.metricArray_smooth s) (w.metric s) h1
  refine he.trans ((div_le_iff₀ (Real.sqrt_pos.mpr (weight_pos y))).mpr ?_)
  have hnorm := (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hC
  refine (mul_le_mul_of_nonneg_left hnorm constant_pos.le).trans ?_
  rw [mul_comm (2 * η - η ^ 2), ← div_le_iff₀ hδ]
  exact Real.le_sqrt_of_sq_le (((le_max_right _ _).trans_lt hy).le.trans (norm_le_weight _))

/-- Both comparisons concern the induced metric in the atlas chart.
The radius depends only on the common bound and the accuracy. -/
theorem WeightedContinuous.window_metric (w : A.WeightedContinuous) (hb : B ⊆ U)
    (hc : IsCompact B) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ s : B, A.endNorm (Set.inclusion hb s) ≤ C) ∧
      ∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ R : ℝ, 2 ≤ R ∧
      ∀ s : B, ∀ y ∈ exterior R, ∀ v : X,
        let χ := (A.slice (Set.inclusion hb s)).chart
        let G := inducedField S I (inclusion J t s.val) g
        (1 - η) ^ 2 * ‖v‖ ^ 2 ≤ Atlas.coefficients χ G y v v ∧
        Atlas.coefficients χ G y v v ≤ (1 + η) ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := w.bound hb hc
  refine ⟨C, hC, hbound, fun η hη hη' =>
    ⟨max 2 ((constant * C / (2 * η - η ^ 2)) ^ 2), le_max_left _ _, ?_⟩⟩
  intro s y hy v χ G
  have he := metric_error w (Set.inclusion hb s) (hbound s) hη hη' hy
  unfold metricArray at he
  rw [← Green.deviation_eq_metricArray, norm_deviation] at he
  obtain ⟨hl, hu⟩ := Harmonic.Finish.close_bounds he v
  rw [← metric_quadratic]
  rw [show 1 - (2 * η - η ^ 2) = (1 - η) ^ 2 by ring] at hl
  exact ⟨hl, hu.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))⟩

end Curvature.Temporal.Space.EndAtlas
