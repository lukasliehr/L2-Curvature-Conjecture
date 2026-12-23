import Curvature.Coulomb.InitialFrame.ChartSize

/-!
# Admissibility and initial chart curvature

Lemma `st:fd038-2:initial-chart`. There are absolute `C_i ≥ 1` and `δ_i > 0` such that for any
vacuum normal chart with `d_in = ‖g(0) - I‖_{H²_{-1/2}} + ‖k(0)‖_{H¹_{-3/2}} ≤ δ_i` the pair
`(g(0),k(0))` is a coordinate datum with `η ≤ η₀`, the initial metric is a chart metric, and at zero
in any adapted orthonormal frame
`‖g-I‖_∞ + ‖D²g‖₂ + ‖Dk‖₂ + ‖𝐑‖_{2,g} + ‖Ric(g)‖_{2,g} + sup_{2≤p≤6} (‖Dg‖_p + ‖k‖_p) + η`
is at most `C_i d_in`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.InitialFrame

open Connection.Temporal (VacuumChart)
open CoordinateDensity (matrix)
open Elliptic.ReferenceChart (leafNorm)
open Harmonic (X ricciSize)
open Initial (leafGram leafSecond startTime initialCost one_le_initialCost curvatureSize
  frameCurvature)
open Sobolev (axis classicalGradient)
open Canonical (lowCost lowCost_pos quadratic)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "I" => 𝓘(ℝ, X)

variable {V : VacuumChart}

/-- The initial metric lies in the band `|g - I| ≤ 1/2`. -/
theorem chart_band (h : eta (chartMetric V) (chartSecond V) ≤ 1/2) (x : X) :
    leafGram V.space 0 x ∈ Canonical.band :=
  congrFun (chart_matrix V) x ▸ Canonical.matrix_band (chart_riemannian V)
    ((Canonical.size_parts (chart_riemannian V)).1.trans h) x

/-- The initial metric is a chart metric. -/
theorem chart_metric (h : eta (chartMetric V) (chartSecond V) ≤ 1/2) :
    Elliptic.ScalarChart.Metric (leafGram V.space 0) where
  smooth := chart_metric_smooth V
  symmetric x := Initial.leafGram_symm V.space x (startTime V).property
  bounds x v := by
    have h₁ := Canonical.band_form (chart_band h x) v
    exact ⟨h₁.1, h₁.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))⟩

theorem chart_lower (h : eta (chartMetric V) (chartSecond V) ≤ 1/2) (x v : X) :
    (1/2:ℝ) * ‖v‖ ^ 2 ≤ V.space.h (0,x) v v := by
  have h₁ := ((chart_metric h).bounds x v).1
  have h₂ := CoordinateDensity.quadratic (chartMetric V) x v
  rw [chart_matrix V] at h₂
  exact h₁.trans_eq h₂

/-- The initial second form is controlled by the size. -/
theorem chart_second_controlled (h : eta (chartMetric V) (chartSecond V) < ⊤) :
    Controlled (eta (chartMetric V) (chartSecond V)) lowCost (leafSecond V.space 0) := by
  have h₁ : normOne (leafSecond V.space 0) ≤ eta (chartMetric V) (chartSecond V) := by
    rw [← chart_components V]
    exact le_add_self
  rw [normOne, Canonical.order_one] at h₁
  exact controlled_of_two (chart_second_smooth V) h (le_self_add.trans h₁) (le_add_self.trans h₁)

/-- The factor of the pointwise curvature bound in `L²(dx)`. -/
def curvatureCost : ℝ := 2 + 3 * lowCost ^ 2

theorem curvatureCost_pos : 0 < curvatureCost := by
  unfold curvatureCost
  positivity

/-- The right side of the pointwise curvature bound in `L²(dx)`. -/
theorem curvature_square (h : eta (chartMetric V) (chartSecond V) ≤ 1/2) :
    eLpNorm (curvatureSize (leafGram V.space 0) (leafSecond V.space 0)) 2 volume ≤
      ENNReal.ofReal curvatureCost * eta (chartMetric V) (chartSecond V) := by
  set η := eta (chartMetric V) (chartSecond V)
  have hη : η ≤ 1 := h.trans (by rw [one_div]; exact ENNReal.inv_le_one.mpr one_le_two)
  have hl := lowCost_pos.le
  obtain ⟨h₁, h₂⟩ := Canonical.low_norms (chart_riemannian V) h
  have h₃ := chart_second_controlled (h.trans_lt (by simp))
  have hg := chart_metric_smooth V
  have hk := chart_second_smooth V
  have hm : quadratic (chartMetric V) = fun x =>
      ‖classicalGradient (classicalGradient (leafGram V.space 0)) x‖ +
        ‖classicalGradient (leafGram V.space 0) x‖ ^ 2 := by
    funext x
    rw [quadratic, chart_matrix V]
  rw [chart_matrix V] at h₁
  rw [hm] at h₂
  have hD := Canonical.gradient_smooth hg
  have m₁ : AEStronglyMeasurable
      (fun x => ‖classicalGradient (classicalGradient (leafGram V.space 0)) x‖ +
        ‖classicalGradient (leafGram V.space 0) x‖ ^ 2) volume :=
    ((Canonical.gradient_smooth hD).continuous.norm.add
      (hD.continuous.norm.pow 2)).aestronglyMeasurable
  have m₂ : AEStronglyMeasurable (fun x => ‖classicalGradient (leafSecond V.space 0) x‖)
      volume := (Canonical.gradient_smooth hk).continuous.norm.aestronglyMeasurable
  have m₃ : AEStronglyMeasurable (fun x => ‖classicalGradient (leafGram V.space 0) x‖) volume :=
    hD.continuous.norm.aestronglyMeasurable
  have m₄ : AEStronglyMeasurable (fun x => ‖leafSecond V.space 0 x‖) volume :=
    hk.continuous.norm.aestronglyMeasurable
  have hp {s t : ℝ≥0∞} (hs : s ≤ ENNReal.ofReal lowCost * η)
      (ht : t ≤ ENNReal.ofReal lowCost * η) : s * t ≤ ENNReal.ofReal (lowCost ^ 2) * η := by
    refine (mul_le_mul' (hs.trans ((mul_le_mul_right hη _).trans_eq (mul_one _))) ht).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hl, sq]
  have h₄ : eLpNorm (classicalGradient (leafSecond V.space 0)) 2 volume ≤ η := by
    have h₅ : normOne (leafSecond V.space 0) ≤ η := by
      rw [← chart_components V]
      exact le_add_self
    rw [normOne, Canonical.order_one] at h₅
    exact le_add_self.trans h₅
  have h₅ : eLpNorm (fun x => ‖classicalGradient (leafGram V.space 0) x‖ *
      ‖leafSecond V.space 0 x‖) 2 volume ≤ ENNReal.ofReal (lowCost ^ 2) * η := by
    refine (holder_three_six m₃ m₄).trans ?_
    rw [eLpNorm_norm, eLpNorm_norm]
    exact hp (h₁ 3 ⟨by norm_num, by norm_num⟩) (h₃.values 6 ⟨by norm_num, le_rfl⟩)
  have h₆ : eLpNorm (fun x => ‖leafSecond V.space 0 x‖ * ‖leafSecond V.space 0 x‖) 2 volume ≤
      ENNReal.ofReal (lowCost ^ 2) * η := by
    refine (holder_three_six m₄ m₄).trans ?_
    rw [eLpNorm_norm, eLpNorm_norm]
    exact hp (h₃.values 3 ⟨by norm_num, by norm_num⟩) (h₃.values 6 ⟨by norm_num, le_rfl⟩)
  have he : curvatureSize (leafGram V.space 0) (leafSecond V.space 0) = fun x =>
      (((‖classicalGradient (classicalGradient (leafGram V.space 0)) x‖ +
        ‖classicalGradient (leafGram V.space 0) x‖ ^ 2) +
          ‖classicalGradient (leafSecond V.space 0) x‖) +
        ‖classicalGradient (leafGram V.space 0) x‖ * ‖leafSecond V.space 0 x‖) +
          ‖leafSecond V.space 0 x‖ * ‖leafSecond V.space 0 x‖ := by
    funext x
    rw [curvatureSize, sq ‖leafSecond V.space 0 x‖]
  rw [he]
  refine (eLpNorm_add_le ((m₁.add m₂).add (m₃.mul m₄)) (m₄.mul m₄) one_le_two).trans ?_
  refine (add_le_add ((eLpNorm_add_le (m₁.add m₂) (m₃.mul m₄) one_le_two).trans (add_le_add
    ((eLpNorm_add_le m₁ m₂ one_le_two).trans (add_le_add h₂
      ((eLpNorm_norm _).trans_le h₄))) h₅)) h₆).trans_eq ?_
  have hc : ENNReal.ofReal curvatureCost = ENNReal.ofReal (1 + lowCost ^ 2) + 1 +
      ENNReal.ofReal (lowCost ^ 2) + ENNReal.ofReal (lowCost ^ 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), curvatureCost]
    congr 1
    ring
  rw [hc]
  ring

/-- The Ricci tensor and the spacetime curvature on the initial leaf in terms of the size. -/
theorem exists_curvature_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ V : VacuumChart,
    eta (chartMetric V) (chartSecond V) ≤ 1/2 → ∀ e : X → Fin 3 → X,
      (∀ x i j, V.space.h (0,x) (e x i) (e x j) = if i = j then 1 else 0) →
      leafNorm (leafGram V.space 0) 2 (fun x => frameCurvature V.space (0,x) (e x)) +
          ricciSize (chart_riemannian V) univ ≤
        ENNReal.ofReal C * eta (chartMetric V) (chartSecond V) := by
  obtain ⟨-, K, hK₀, hK⟩ := Initial.chart_geometry
  obtain ⟨L, hL₀, hL⟩ := Elliptic.ScalarChart.comparison.{0}
  let c : ℝ := (4 ^ (3/2:ℝ)) ^ (1/2:ℝ) * (1080 * (1 + lowCost ^ 2))
  have hk := hK₀.le
  have hq := curvatureCost_pos.le
  have hL' : 0 ≤ |L| := abs_nonneg L
  have hc : 0 ≤ c := by positivity
  refine ⟨|L| * (K * curvatureCost) + c, by positivity, fun V h e he => ?_⟩
  rw [ENNReal.ofReal_add (by positivity) hc, add_mul]
  refine add_le_add ?_ ?_
  · have h₁ := ((hL _ (chart_metric h)).arrays _
      (fun x : X => frameCurvature V.space (0,x) (e x)) 2 one_le_two).1
    refine h₁.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_abs_self L)) _).trans ?_)
    rw [ENNReal.ofReal_mul hL', mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_mul hk, mul_assoc]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := curvatureSize (leafGram V.space 0)
      (leafSecond V.space 0)) (.of_forall fun x => ?_) 2).trans
        (mul_le_mul_right (curvature_square h) _)
    have h₂ := (hK V 0 (startTime V).property x (chart_lower h x)).2 (e x) (he x)
    refine (le_add_of_nonneg_left (norm_nonneg _)).trans (h₂.trans ?_)
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hk
  · refine (Canonical.ricci_estimate (chart_riemannian V) fun x => ?_).trans ?_
    · rw [chart_matrix V]
      exact chart_band h x
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), mul_assoc, mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right
        (Canonical.low_norms (chart_riemannian V) h).2 _) _

/-- Lemma `st:fd038-2:initial-chart`. The constants are chosen before the chart. -/
theorem initial_chart : ∃ C_i δ_i : ℝ, 1 ≤ C_i ∧ 0 < δ_i ∧ ∀ V : VacuumChart,
    chartSize V ≤ ENNReal.ofReal δ_i →
    (Datum (chartMetric V) (chartSecond V) ∧
      eta (chartMetric V) (chartSecond V) ≤ ENNReal.ofReal threshold) ∧
    Elliptic.ScalarChart.Metric (leafGram V.space 0) ∧
    ∀ e : X → Fin 3 → X,
      (∀ x i j, V.space.h (0,x) (e x i) (e x j) = if i = j then 1 else 0) →
      (⨆ x, ‖leafGram V.space 0 x - 1‖ₑ) +
          eLpNorm (classicalGradient (classicalGradient (leafGram V.space 0))) 2 volume +
          eLpNorm (classicalGradient (leafSecond V.space 0)) 2 volume +
          leafNorm (leafGram V.space 0) 2 (fun x => frameCurvature V.space (0,x) (e x)) +
          ricciSize (chart_riemannian V) univ +
          (⨆ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm (classicalGradient (leafGram V.space 0)) p volume +
            eLpNorm (leafSecond V.space 0) p volume) +
          eta (chartMetric V) (chartSecond V) ≤
        ENNReal.ofReal C_i * chartSize V := by
  obtain ⟨C, hC₀, hC⟩ := exists_curvature_bound
  have hw := one_le_initialCost
  have hw₀ : 0 < 5 * initialCost := by linarith
  refine ⟨initialCost + (C + 1) * (5 * initialCost), threshold / (5 * initialCost), ?_,
    div_pos threshold_pos hw₀, fun V hV => ?_⟩
  · have := mul_nonneg hC₀ hw₀.le
    linarith
  have ht : chartSize V < ⊤ := hV.trans_lt ENNReal.ofReal_lt_top
  have hη := chart_eta V ht
  have h₁ : eta (chartMetric V) (chartSecond V) ≤ ENNReal.ofReal threshold := by
    refine hη.trans ((mul_le_mul_right hV _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hw₀.le, mul_div_cancel₀ _ hw₀.ne']
  have h₂ : eta (chartMetric V) (chartSecond V) ≤ 1/2 := by
    refine (h₁.trans (ENNReal.ofReal_le_ofReal threshold_le_half)).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  refine ⟨⟨chart_datum V ht, h₁⟩, chart_metric h₂, fun e he => ?_⟩
  have h₃ := hC V h₂ e he
  have h₄ := weighted_estimate V ht
  set a : ℝ≥0∞ := ⨆ x, ‖leafGram V.space 0 x - 1‖ₑ
  set b := eLpNorm (classicalGradient (classicalGradient (leafGram V.space 0))) 2 volume
  set c := eLpNorm (classicalGradient (leafSecond V.space 0)) 2 volume
  set s : ℝ≥0∞ := ⨆ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm (classicalGradient (leafGram V.space 0)) p volume +
          eLpNorm (leafSecond V.space 0) p volume
  set r := leafNorm (leafGram V.space 0) 2 (fun x => frameCurvature V.space (0,x) (e x))
  set q := ricciSize (chart_riemannian V) univ
  set η := eta (chartMetric V) (chartSecond V)
  calc a + b + c + r + q + s + η = (a + b + c + s) + ((r + q) + η) := by ring
    _ ≤ ENNReal.ofReal initialCost * chartSize V + (ENNReal.ofReal C * η + η) :=
        add_le_add h₄ (add_le_add h₃ le_rfl)
    _ = ENNReal.ofReal initialCost * chartSize V + ENNReal.ofReal (C + 1) * η := by
        rw [ENNReal.ofReal_add hC₀ zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    _ ≤ ENNReal.ofReal initialCost * chartSize V +
          ENNReal.ofReal (C + 1) * (ENNReal.ofReal (5 * initialCost) * chartSize V) :=
        add_le_add le_rfl (mul_le_mul_right hη _)
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith), ← add_mul,
          ← ENNReal.ofReal_add (by linarith) (mul_nonneg (by linarith) hw₀.le)]

end Curvature.Coulomb.InitialFrame
