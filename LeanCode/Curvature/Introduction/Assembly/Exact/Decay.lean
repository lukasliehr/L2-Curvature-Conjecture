import Curvature.Introduction.Development.CoreBalls.Ratio
import Curvature.Introduction.Development.EndCurvature.Coordinates
import Curvature.Harmonic.Finish.Density
import Curvature.Restart.EndAtlas.Basic
import Curvature.Hilbert.NFAtlas.Partial

/-!
# The decay test in one exterior chart

Second assertion of Lemma 1.18 (`st:ff001-1:exact`). The test is a
finite list of pointwise bounds on the whole coordinate exterior. The
metric is close to the Euclidean one beyond a large radius. This makes
the coordinate cores compact and bounds all volume ratios from below.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature
open Harmonic (X metricMatrix metric_quadratic volumeMeasure)
open Weighted (exterior Index degree)
open Extension.Classical (classicalPartial)

local notation "I" => 𝓘(ℝ,X)

universe u

/-- The sufficient condition at order `m`. The complement of the chart
domain is compact and its image is the full exterior of radius `R`.
The nine entries of a coordinate array carry the Euclidean length. -/
structure DecayTest (D : MaximalData.{u}) (m : ℕ) where
  R : ℝ
  radius : 1 ≤ R
  χ : OpenPartialHomeomorph D.M X
  atlas : χ ∈ maximalAtlas I ∞ D.M
  compact : IsCompact χ.sourceᶜ
  target : χ.target = (exterior R : Set X)
  δ : ℝ
  rate : 1/2 < δ
  B : ℝ
  positive : 0 < B
  metric : ∀ α : Index, degree α ≤ m+2 → ∀ y ∈ exterior R,
    ‖classicalPartial α (fun z => metricMatrix χ D.g z - 1) y‖ ≤ B * ‖y‖ ^ (-δ - degree α)
  second : ∀ α : Index, degree α ≤ m+1 → ∀ y ∈ exterior R,
    ‖classicalPartial α (metricMatrix χ D.k) y‖ ≤ B * ‖y‖ ^ (-1 - δ - degree α)

namespace DecayTest

variable {D : MaximalData.{u}} {m : ℕ} (T : DecayTest D m)

abbrev G : X → RicciCoordinates.Mat 3 := metricMatrix T.χ D.g

abbrev Q : X → RicciCoordinates.Mat 3 := metricMatrix T.χ D.k

theorem data : Calculus.ProductDerivative.Data (exterior T.R : Set X) T.G T.Q := by
  have h := Development.EndCurvature.chart_data D.metric T.atlas D.k_regular
  rwa [T.target] at h

theorem rate_pos : 0 < T.δ := one_half_pos.trans T.rate

theorem deviation_le {y : X} (hy : y ∈ exterior T.R) : ‖T.G y - 1‖ ≤ T.B * ‖y‖ ^ (-T.δ) := by
  have h := T.metric 0 (by simp) y hy
  rwa [ClassicalLapse.NFAtlas.partial_zero,Weighted.degree_zero,Nat.cast_zero,sub_zero] at h

theorem deviation_const {y : X} (hy : y ∈ exterior T.R) : ‖T.G y - 1‖ ≤ T.B :=
  (T.deviation_le hy).trans (mul_le_of_le_one_right T.positive.le
    (Real.rpow_le_one_of_one_le_of_nonpos (T.radius.trans (le_of_lt hy))
      (neg_nonpos.mpr T.rate_pos.le)))

theorem exists_tail : ∃ L : ℝ, T.R + 1 < L ∧ T.B * L ^ (-T.δ) ≤ 1/2 := by
  have h : Tendsto (fun L : ℝ => T.B * L ^ (-T.δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop T.rate_pos).const_mul T.B
  exact ((eventually_gt_atTop (T.R+1)).and (h.eventually_le_const (by norm_num))).exists

/-- A radius beyond which the metric is within one half of the
Euclidean one. -/
def L : ℝ := T.exists_tail.choose

theorem L_gt : T.R + 1 < T.L := T.exists_tail.choose_spec.1

theorem R_lt : T.R < T.L := (lt_add_one _).trans T.L_gt

theorem one_lt : 1 < T.L := T.radius.trans_lt T.R_lt

theorem tail_subset : (exterior T.L : Set X) ⊆ exterior T.R := fun _ hy => T.R_lt.trans hy

theorem tail_deviation {y : X} (hy : y ∈ exterior T.L) : ‖T.G y - 1‖ ≤ 1/2 :=
  (T.deviation_le (T.tail_subset hy)).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans T.one_lt) (le_of_lt hy)
      (neg_nonpos.mpr T.rate_pos.le)) T.positive.le).trans T.exists_tail.choose_spec.2)

theorem upper_form {y : X} (hy : y ∈ exterior T.R) (v : X) :
    Atlas.coefficients T.χ D.g y v v ≤ (1+T.B) * ‖v‖^2 := by
  rw [← metric_quadratic]
  exact (Harmonic.Finish.close_bounds (T.deviation_const hy) v).2

theorem tail_form {y : X} (hy : y ∈ exterior T.L) (v : X) :
    (2:ℝ)⁻¹ * ‖v‖^2 ≤ Atlas.coefficients T.χ D.g y v v ∧
      Atlas.coefficients T.χ D.g y v v ≤ 2 * ‖v‖^2 := by
  rw [← metric_quadratic]
  obtain ⟨hl,hu⟩ := Harmonic.Finish.close_bounds (T.tail_deviation hy) v
  constructor <;> linarith [sq_nonneg ‖v‖]

/-- The upper bound is used on the whole chart and the lower bound
only on the far tail. -/
theorem compact_cap {s : ℝ} (hs : T.R < s) : IsCompact (Green.endCap T.χ s) := by
  have hb : (2:ℝ) ≤ max (1+T.B) 2 := le_max_right _ _
  exact (Green.compact_caps D.metric T.atlas T.target (zero_lt_one.trans_le T.radius) hs
    (b := max (1+T.B) 2) (one_le_two.trans hb)
    (fun y hy v => (T.upper_form (T.target.le hy) v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) T.R_lt.le
    (fun y hy v => (mul_le_mul_of_nonneg_right (inv_anti₀ two_pos hb) (sq_nonneg _)).trans
      (T.tail_form hy v).1) T.compact D.complete).2.1

/-- The original chart restricted to the far tail. -/
def tailChart : OpenPartialHomeomorph D.M X :=
  (T.χ.symm.restrOpen (exterior T.L) (exterior T.L).isOpen).symm

theorem tailChart_target : T.tailChart.target = (exterior T.L : Set X) :=
  inter_eq_right.mpr (T.tail_subset.trans T.target.ge)

theorem tailChart_atlas : T.tailChart ∈ maximalAtlas I ∞ D.M := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨(contMDiffOn_of_mem_maximalAtlas T.atlas).mono (fun _ hx => hx.1),
    (contMDiffOn_symm_of_mem_maximalAtlas T.atlas).mono (fun _ hx => hx.1)⟩

theorem tailChart_compact : IsCompact T.tailChart.sourceᶜ := T.compact_cap T.R_lt

theorem tailChart_matrix (k : BilinearField I D.M) :
    metricMatrix T.tailChart k = metricMatrix T.χ k := rfl

theorem tailChart_comparison : Harmonic.Comparison D.g T.tailChart 2 :=
  fun _ hy v => T.tail_form (T.tailChart_target.le hy) v

/-- The far tail as an initial end of the restart construction. -/
def tailEnd : Restart.EndAtlas.End D where
  R := T.L
  Λ := 2
  radius := T.one_lt.le
  Φ := T.tailChart
  atlas := T.tailChart_atlas
  compact := T.tailChart_compact
  target := T.tailChart_target
  comparison := ⟨Subset.rfl,one_le_two,fun _ hy =>
    T.tailChart_comparison _ (T.tailChart.image_source_eq_target.le hy)⟩

include T in
/-- Unit coordinate balls bound the volume ratios on the tail. A finite
cover bounds them on the compact core. -/
theorem volume_positive : 0 < volumeRadius D.metric 1 := by
  obtain ⟨c,hc,hb⟩ := volumeRadius.compact_lower D.metric D.complete
    (T.compact_cap (s := T.L+1) (T.R_lt.trans (lt_add_one _)))
  let d : ℝ := (1/2/2)^3 * (4*π/3) * min 1 (1/2*1) ^ 3
  have hd : 0 < d := by unfold d; positivity
  have h : min c d ≤ (volumeRadius D.metric 1).toReal := by
    refine (volumeRadius.real_le_iff D.metric D.complete (le_min hc.le hd.le)).mpr
      fun x r hr => ?_
    by_cases hx : x ∈ Green.endCap T.χ (T.L+1)
    · exact (min_le_left _ _).trans (hb x hx r hr)
    · obtain ⟨hs,hn⟩ : x ∈ T.χ.source ∧ T.χ x ∈ exterior (T.L+1) := not_not.mp hx
      refine (min_le_right _ _).trans (volumeRadius.translated_lower D.metric D.complete
        T.atlas hs one_pos (by norm_num) (by norm_num) (fun y hy => ?_) hr)
      have hy' : y + T.χ x ∈ exterior T.L := by
        have h₁ := norm_sub_norm_le (T.χ x) (-y)
        rw [sub_neg_eq_add,norm_neg,add_comm (T.χ x)] at h₁
        have h₂ : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
        have h₃ : T.L + 1 < ‖T.χ x‖ := hn
        change T.L < ‖y + T.χ x‖
        linarith
      refine ⟨T.target.ge (T.tail_subset hy'),fun v => ?_⟩
      obtain ⟨hl,hu⟩ := T.tail_form hy' v
      constructor <;> linarith [sq_nonneg ‖v‖]
  exact (ENNReal.toReal_pos_iff.mp ((lt_min hc hd).trans_le h)).1

end DecayTest
end Curvature
