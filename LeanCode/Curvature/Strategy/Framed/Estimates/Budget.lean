import Curvature.Strategy.Framed.Estimates.Rules

/-!
# Metric, curvature and connection budgets

Lemma `st:fd154-3:vacuum-budget`. The essential suprema of the data bound the same norms on every
leaf, at both time faces too. The Gauss equation and the Sobolev inequality of a comparable leaf
then control the Ricci tensor, the second form and the connection in the budget of size `Lm`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open GlobalChart (sobolevFactor)
open Green.LogLapse (K dK R)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open ReferenceLapse (one_le_sobolev)

local notation "S" => 𝓘(ℝ,X)

/-- The sum of two extended norms with real bounds. -/
theorem add_le_ofReal {a b : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a ≤ ENNReal.ofReal x) (hb : b ≤ ENNReal.ofReal y) : a + b ≤ ENNReal.ofReal (x+y) :=
  (add_le_add ha hb).trans_eq (ENNReal.ofReal_add hx hy).symm

namespace Framed

variable {s : ℝ} (B : Framed s) {t : ℝ}

/-- The sum of `st:fd154-3:vacuum-budget` on one leaf. The connection arrays consist of the
independent lowered pairs, and the lengths of tensors are taken with the metric of the leaf. -/
def budget (ht : t ∈ Icc 0 s) : ℝ≥0∞ :=
  let hg := B.leaf_riemannian ht
  let μ := volumeMeasure hg
  B.leafNorm t 2 B.R + eLpNorm (R hg) 2 μ + eLpNorm (K hg (B.leafK t)) 2 μ +
    eLpNorm (dK hg (B.leafK t)) 2 μ + eLpNorm (K hg (B.leafK t)) 3 μ +
    eLpNorm (K hg (B.leafK t)) 6 μ + B.leafNorm t 3 B.pairs + B.leafNorm t 6 B.pairs +
    B.leafNorm t 2 (B.d B.pairs) + B.leafNorm t 4 B.pairs₀ + B.leafNorm t 6 B.pairs₀

/-- The separate bounds in the budget. -/
structure Budget (ht : t ∈ Icc 0 s) (a : ℝ≥0∞) : Prop where
  curvature : B.leafNorm t 2 B.R ≤ a
  ricci : eLpNorm (R (B.leaf_riemannian ht)) 2 (volumeMeasure (B.leaf_riemannian ht)) ≤ a
  second_two : eLpNorm (K (B.leaf_riemannian ht) (B.leafK t)) 2
    (volumeMeasure (B.leaf_riemannian ht)) ≤ a
  d_second : eLpNorm (dK (B.leaf_riemannian ht) (B.leafK t)) 2
    (volumeMeasure (B.leaf_riemannian ht)) ≤ a
  second_three : eLpNorm (K (B.leaf_riemannian ht) (B.leafK t)) 3
    (volumeMeasure (B.leaf_riemannian ht)) ≤ a
  second_six : eLpNorm (K (B.leaf_riemannian ht) (B.leafK t)) 6
    (volumeMeasure (B.leaf_riemannian ht)) ≤ a
  pairs_three : B.leafNorm t 3 B.pairs ≤ a
  pairs_six : B.leafNorm t 6 B.pairs ≤ a
  d_pairs : B.leafNorm t 2 (B.d B.pairs) ≤ a
  temporal_four : B.leafNorm t 4 B.pairs₀ ≤ a
  temporal_six : B.leafNorm t 6 B.pairs₀ ≤ a

variable {B} in
theorem budget_parts {ht : t ∈ Icc 0 s} {a : ℝ≥0∞} (h : B.budget ht ≤ a) : B.Budget ht a := by
  have h₁₀ := le_self_add.trans h
  have h₉ := le_self_add.trans h₁₀
  have h₈ := le_self_add.trans h₉
  have h₇ := le_self_add.trans h₈
  have h₆ := le_self_add.trans h₇
  have h₅ := le_self_add.trans h₆
  have h₄ := le_self_add.trans h₅
  have h₃ := le_self_add.trans h₄
  have h₂ := le_self_add.trans h₃
  exact ⟨le_self_add.trans h₂,le_add_self.trans h₂,le_add_self.trans h₃,le_add_self.trans h₄,
    le_add_self.trans h₅,le_add_self.trans h₆,le_add_self.trans h₇,le_add_self.trans h₈,
    le_add_self.trans h₉,le_add_self.trans h₁₀,le_add_self.trans h⟩

variable {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}

/-- The Sobolev inequality for a finite array on a comparable leaf. -/
theorem array_sobolev (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) (ht : t ∈ Icc 0 s) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (hc : Comparable (B.leafMetric t) Λ)
    (hN : B.leafNorm t 2 U < ⊤ ∨ B.leafNorm t 4 U < ⊤) :
    B.leafNorm t 6 U ≤ ENNReal.ofReal (sobolevFactor Λ) * B.leafNorm t 2 (B.d U) := by
  have he (p : ℝ≥0∞) : eLpNorm (arrayAt U t) p (volumeMeasure (B.leaf_riemannian ht)) =
      B.leafNorm t p U := by
    rw [B.leafNorm_eq ht,← eLpNorm_norm]
    simp only [arrayAt_norm]
  have hc' : Comparable (GlobalChart.metric (B.leafMetric t) cartesian) Λ :=
    (cartesian_metric (B.leafMetric t)).symm ▸ hc
  have h := Elliptic.ReferenceLapse.array_six (B.leaf_riemannian ht) cartesian
    (EuclideanSpace.basisFun (Fin 3) ℝ) hΛ hc'
    (contMDiff_iff_contDiff.mpr (arrayAt_smooth hU ht))
    (hN.imp (fun h => (he 2).trans_lt h) fun h => (he 4).trans_lt h)
  simp only [B.arrayAt_deriv hU ht] at h
  refine ((he 6).symm.trans_le h).trans (le_of_eq ?_)
  rw [B.leafNorm_eq ht]
  rfl

theorem pairs_le {p : ℝ≥0∞} (ht : t ∈ Icc 0 s) :
    B.leafNorm t p B.pairs ≤ B.leafNorm t p B.spatial := by
  rw [B.leafNorm_factor (Real.sqrt_nonneg 2) ht fun z hz => B.spatial_len hz]
  refine le_mul_of_one_le_left' ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.mpr one_le_two)

theorem second_le {p : ℝ≥0∞} (ht : t ∈ Icc 0 s) :
    eLpNorm (K (B.leaf_riemannian ht) (B.leafK t)) p (volumeMeasure (B.leaf_riemannian ht)) ≤
      B.leafNorm t p B.spatial := by
  rw [B.leafNorm_eq ht]
  exact eLpNorm_mono fun x => (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le
    ((B.K_le ht x).trans (le_abs_self _))

end Framed

namespace NormalData

variable {s m : ℝ} (D : NormalData s m) {t : ℝ}

/-- The bounds of the data on one leaf. -/
structure SliceBounds (t : ℝ) : Prop where
  curvature : D.leafNorm t 2 D.R ≤ ENNReal.ofReal m
  spatial : D.leafNorm t 2 D.pairs ≤ ENNReal.ofReal m
  d_spatial : D.leafNorm t 2 (D.d D.pairs) ≤ ENNReal.ofReal m
  temporal : D.leafNorm t 4 D.pairs₀ ≤ ENNReal.ofReal m
  d_temporal : D.leafNorm t 2 (D.d D.pairs₀) ≤ ENNReal.ofReal m

theorem slice_bounds (ht : t ∈ Icc 0 s) : D.SliceBounds t := by
  have h₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have h₄ : ENNReal.ofReal 4 = 4 := ENNReal.ofReal_ofNat 4
  have b₁ := D.leaf_bound (fun i => (D.R_smooth i).continuousOn) (p := 2) (by norm_num) ht
  have b₂ := D.leaf_bound (fun i => (D.pairs_smooth i).continuousOn) (p := 2) (by norm_num) ht
  have b₃ := D.leaf_bound (fun i => (D.d_smooth D.pairs_smooth i).continuousOn) (p := 2)
    (by norm_num) ht
  have b₄ := D.leaf_bound (fun i => (D.pairs₀_smooth i).continuousOn) (p := 4) (by norm_num) ht
  have b₅ := D.leaf_bound (fun i => (D.d_smooth D.pairs₀_smooth i).continuousOn) (p := 2)
    (by norm_num) ht
  rw [h₂] at b₁ b₂ b₃ b₅
  rw [h₄] at b₄
  exact ⟨b₁.trans D.curvature,b₂.trans (le_self_add.trans D.spatial),
    b₃.trans (le_add_self.trans D.spatial),b₄.trans (le_self_add.trans D.temporal),
    b₅.trans (le_add_self.trans D.temporal)⟩

/-- The input of the leaf estimates with the full connection arrays. -/
theorem leaf_input (ht : t ∈ Icc 0 s) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hc : Comparable (D.leafMetric t) Λ) :
    D.LeafBound Λ (√2 * m) t := by
  have H := D.slice_bounds ht
  have h₂ : (1:ℝ) ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  refine ⟨ht,hΛ,mul_nonneg (Real.sqrt_nonneg 2) D.size.le,hc,H.curvature.trans
    (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left D.size.le h₂)),?_,?_⟩
  · rw [D.leafNorm_factor (Real.sqrt_nonneg 2) ht fun z hz => D.spatial_len hz,
      ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    exact mul_le_mul_right H.spatial _
  · rw [D.leafNorm_factor (Real.sqrt_nonneg 2) ht fun z hz => D.d_spatial_len hz,
      ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    exact mul_le_mul_right H.d_spatial _

end NormalData

/-- The numerical constant of the budget. -/
def budgetFactor : ℝ := 8 + 7 * sobolevFactor 2 + 6 * sobolevFactor 2 ^ (3/2:ℝ)

theorem one_le_budgetFactor : 1 ≤ budgetFactor := by
  have h₁ : 1 ≤ sobolevFactor 2 := one_le_sobolev one_le_two
  have h₂ := Real.rpow_nonneg (zero_le_one.trans h₁) (3/2:ℝ)
  rw [budgetFactor]
  linarith only [h₁,h₂]

/-- **Lemma** `st:fd154-3:vacuum-budget`, with the constant `budgetFactor`. The comparison of the
metric is used on the leaf at time t only. -/
theorem NormalData.budget_le {s m : ℝ} (D : NormalData s m) (hm : m ≤ 1) {t : ℝ}
    (ht : t ∈ Icc 0 s) (hc : Comparable (D.leafMetric t) 2) :
    D.budget ht ≤ ENNReal.ofReal (budgetFactor * m) := by
  have hm₀ := D.size.le
  have H := D.slice_bounds ht
  have L := D.leaf_input ht one_le_two hc
  have hS : 1 ≤ sobolevFactor 2 := one_le_sobolev one_le_two
  have hS₀ : 0 ≤ sobolevFactor 2 := zero_le_one.trans hS
  have hσ := Real.rpow_nonneg hS₀ (3/2:ℝ)
  have hq : √2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hq₀ : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hsq : (√2 * m) ^ 2 ≤ 2 * m := by
    rw [mul_pow,Real.sq_sqrt zero_le_two]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hm₀ hm two_ne_zero) zero_le_two
  have hσm : sobolevFactor 2 ^ (3/2:ℝ) * (√2 * m) ^ 2 ≤ sobolevFactor 2 ^ (3/2:ℝ) * (2 * m) :=
    mul_le_mul_of_nonneg_left hsq hσ
  have hqm : √2 * m ≤ 3/2 * m := mul_le_mul_of_nonneg_right hq hm₀
  have hSm : max 1 (sobolevFactor 2) * (√2 * m) ≤ sobolevFactor 2 * (3/2 * m) := by
    rw [max_eq_right hS]
    exact mul_le_mul_of_nonneg_left hqm hS₀
  have r₁ := (L.ricci_two D.vacuum D.maximal).trans
    (ENNReal.ofReal_le_ofReal (add_le_add hqm hσm))
  have r₂ := L.second_two.trans (ENNReal.ofReal_le_ofReal hqm)
  have r₃ := L.second_derivative_two.trans (ENNReal.ofReal_le_ofReal
    (add_le_add hqm (mul_le_mul_of_nonneg_left hσm zero_le_two)))
  have a₃ := (L.connection_bound (p := 3) (by norm_num) (by norm_num)).trans
    (ENNReal.ofReal_le_ofReal hSm)
  have a₆ := (L.connection_bound (p := 6) (by norm_num) le_rfl).trans
    (ENNReal.ofReal_le_ofReal hSm)
  have b₆ : D.leafNorm t 6 D.pairs₀ ≤ ENNReal.ofReal (sobolevFactor 2 * m) := by
    rw [ENNReal.ofReal_mul hS₀]
    exact (D.array_sobolev D.pairs₀_smooth ht one_le_two hc
      (.inr (H.temporal.trans_lt ENNReal.ofReal_lt_top))).trans (mul_le_mul_right H.d_temporal _)
  have n₁ : 0 ≤ 3/2 * m := by positivity
  have n₂ : 0 ≤ sobolevFactor 2 ^ (3/2:ℝ) * (2 * m) := by positivity
  have n₃ : 0 ≤ sobolevFactor 2 * (3/2 * m) := by positivity
  have n₄ : 0 ≤ sobolevFactor 2 * m := by positivity
  have h := add_le_ofReal (by positivity) n₄ (add_le_ofReal (by positivity) hm₀
    (add_le_ofReal (by positivity) hm₀ (add_le_ofReal (by positivity) n₃
      (add_le_ofReal (by positivity) n₃ (add_le_ofReal (by positivity) n₃
        (add_le_ofReal (by positivity) n₃ (add_le_ofReal (by positivity) (by positivity)
          (add_le_ofReal (by positivity) n₁ (add_le_ofReal hm₀ (by positivity)
            H.curvature r₁) r₂) r₃) ((D.second_le ht).trans a₃)) ((D.second_le ht).trans a₆))
              ((D.pairs_le ht).trans a₃)) ((D.pairs_le ht).trans a₆)) H.d_spatial) H.temporal) b₆
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [budgetFactor]
  linarith only [hm₀]

/-- **Lemma** `st:fd154-3:vacuum-budget`. There is a numerical `L ≥ 1` such that every datum of
size `m ≤ 1` with `I/2 ≤ g ≤ 2I` has the budget `Lm` on every leaf, at both time faces too. -/
theorem vacuum_budget : ∃ L : ℝ, 1 ≤ L ∧ ∀ {s m : ℝ} (D : NormalData s m), m ≤ 1 →
    (∀ t ∈ Icc 0 s, Comparable (D.leafMetric t) 2) →
      ∀ {t : ℝ} (ht : t ∈ Icc 0 s), D.budget ht ≤ ENNReal.ofReal (L*m) :=
  ⟨budgetFactor,one_le_budgetFactor,fun D hm hc _ ht => D.budget_le hm ht (hc _ ht)⟩

end Curvature.Optical.Lapse
