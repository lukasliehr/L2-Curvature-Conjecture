import Curvature.ScalarRegion.Sections.Extension
import Curvature.Analysis.Lorentz.Two.Fatou
import Curvature.Analysis.Lorentz.Sobolev

/-!
# The two interior ball norms

Lemma 124.4 (`st:a2-regional-fill:sections`). Both the strong and
the rearrangement norm pass by the same upper bound for measures.
The constants only depend on the comparison and the lower radius.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.ScalarRegion.Sections
open Harmonic (X)
open Sobolev (axis classicalGradient S₃)
open SpatialCap (Comparable)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {G : X → Chart.Form X} {v : X → E}
    {r₀ r Λ : ℝ} {W : Set X}

theorem volume_le {A : Set X} (hA : MeasurableSet A) (hΛ : 1 ≤ Λ)
    (hs : ∀ x ∈ A, ∀ u w, G x u w = G x w u)
    (hc : ∀ x ∈ A, Comparable Λ (G x)) :
    (MetricNorm.measure G).restrict A ≤ ENNReal.ofReal (Λ^(3/2:ℝ)) • (volume : Measure X) := by
  rw [MetricNorm.measure,restrict_withDensity hA]
  refine Measure.le_iff.mpr fun U hU => ?_
  rw [withDensity_apply _ hU,Measure.smul_apply,smul_eq_mul]
  have h : ∀ᵐ x ∂(volume.restrict A).restrict U,
      ENNReal.ofReal (MetricNorm.density (G x)) ≤ ENNReal.ofReal (Λ^(3/2:ℝ)) :=
    (ae_restrict_of_ae ((ae_restrict_mem hA).mono fun x hx =>
      ENNReal.ofReal_le_ofReal ((SpatialCap.density_bound hΛ (hs x hx) (hc x hx)).1.2)))
  refine (lintegral_mono_ae h).trans ?_
  rw [setLIntegral_const]
  exact mul_le_mul_right (Measure.restrict_le_self _) _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem lp_le {A : Set X} (hA : MeasurableSet A) (hΛ : 1 ≤ Λ)
    (hs : ∀ x ∈ A, ∀ u w, G x u w = G x w u)
    (hc : ∀ x ∈ A, Comparable Λ (G x)) (v : X → E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm v p ((MetricNorm.measure G).restrict A) ≤
      ENNReal.ofReal (Λ^(3/2:ℝ)) * eLpNorm v p volume := by
  have hh := eLpNorm_le_of_measure_le_smul (f := v) (p := p) (volume_le hA hΛ hs hc)
  refine hh.trans (mul_le_mul_left ?_ _)
  have hd : 1 ≤ ENNReal.ofReal (Λ ^ (3/2:ℝ)) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_rpow hΛ (by norm_num))
  conv_rhs => rw [← ENNReal.rpow_one (ENNReal.ofReal _)]
  exact ENNReal.rpow_le_rpow_of_exponent_le hd (by
    rw [one_div]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by
      rw [ENNReal.ofReal_one]; exact ENNReal.inv_le_one.mpr hp))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem two_le {A : Set X} (hA : MeasurableSet A) (hΛ : 1 ≤ Λ)
    (hs : ∀ x ∈ A, ∀ u w, G x u w = G x w u)
    (hc : ∀ x ∈ A, Comparable Λ (G x)) (v : X → E) :
    Lorentz.two ((MetricNorm.measure G).restrict A) v 6 ≤
      ENNReal.ofReal (Λ^(3/2:ℝ)) * Lorentz.two volume v 6 := by
  let D := ENNReal.ofReal (Λ^(3/2:ℝ))
  have hd : 1 ≤ D := ENNReal.one_le_ofReal.mpr (Real.one_le_rpow hΛ (by norm_num))
  have he : D ^ (1 / (6:ℝ)) ≤ D :=
    (ENNReal.rpow_le_rpow_of_exponent_le hd (by norm_num : (1:ℝ) / 6 ≤ 1)).trans_eq
      (ENNReal.rpow_one _)
  refine le_trans (Lorentz.two_mono_distribution (C := D) (g := v)
    (ν := volume) (by norm_num) ?_) (mul_le_mul_left he _)
  intro a _
  exact volume_le hA hΛ hs hc _

def sobolev := S₃ * (1 + 6*Lorentz.Cθ)

def interiorConstant (Λ : ℝ) := Λ^(3/2:ℝ) * sobolev

theorem sobolev_pos : 0 < sobolev := by
  have := Lorentz.Cθ_nonneg
  have := Sobolev.S₃_pos
  unfold sobolev
  positivity

omit [FiniteDimensional ℝ E] in
theorem compact_norms (hΛ : 1 ≤ Λ) {A : Set X} (hA : MeasurableSet A)
    (hs : ∀ x ∈ A, ∀ u w, G x u w = G x w u)
    (hc : ∀ x ∈ A, Comparable Λ (G x)) (hv : ContDiff ℝ 1 v) (hk : HasCompactSupport v) :
    eLpNorm v 6 ((MetricNorm.measure G).restrict A) + Lorentz.two ((MetricNorm.measure G).restrict A) v 6 ≤
      ENNReal.ofReal (interiorConstant Λ) * eLpNorm (classicalGradient v) 2 volume := by
  refine (add_le_add (lp_le hA hΛ hs hc v (by norm_num : (1:ℝ≥0∞) ≤ 6))
    (two_le hA hΛ hs hc v)).trans ?_
  have hp := zero_lt_one.trans_le hΛ
  rw [← mul_add,interiorConstant,ENNReal.ofReal_mul (by positivity),mul_assoc]
  exact mul_le_mul_right (Lorentz.compact_sobolev hv hk) _

end Curvature.ScalarRegion.Sections
