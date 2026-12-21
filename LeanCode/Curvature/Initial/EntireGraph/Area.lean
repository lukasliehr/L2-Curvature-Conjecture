import Curvature.Initial.EntireGraph.Induced
import Curvature.Geometry.Temporal.Interior.Model
import Curvature.Measure.Coarea.FoliationChart.Volume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The induced area and the disk comparison

Lemma 49.38 (`st:fd062-3:graph`). The global chart carries the
Riemannian volume of the pullback. Its pushforward is supported
on the entire graph and applies to open and closed balls.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Matrix
open scoped ENNReal ContDiff Matrix.Norms.Frobenius Manifold Real
noncomputable section

namespace Curvature.Initial.EntireGraph
open Parabolic.Graph (Plane Ambient Field)
open RicciCoordinates (Mat form field)
local notation "I" => 𝓘(ℝ,Plane)
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

def chartArea (Q : Mat 3) (g : Field) (f : Plane → ℝ) : Measure Plane :=
  volume.withDensity fun y => ENNReal.ofReal (rho Q g f y)

def area (Q : Mat 3) (g : Field) (f : Plane → ℝ) : Measure Ambient :=
  (chartArea Q g f).map (F Q f)

variable {Q : Mat 3} {g : Field} {f : Plane → ℝ} {L : ℝ}
    (hQ : Qᵀ * Q = 1) (hg : ∀ x, (g x).PosDef) (hs : ContDiff ℝ ∞ g)
    (hb : ∀ x, Comparable (g x)) (hf : ContDiff ℝ ∞ f)
    (hl : ∀ y, ‖fderiv ℝ f y‖ ≤ L)

include hQ hg hs hf in
theorem riemannian : IsRiemannian I (Temporal.Interior.field (field (induced Q g f))) :=
  ⟨Temporal.Interior.smooth (induced_metric hQ hg hf hs),
    fun y _ hv => Parabolic.Graph.form_positive (induced_pos hQ hg f y) hv⟩

theorem chart_area : (riemannian hQ hg hs hf).volumeMeasure basis = chartArea Q g f := by
  have hc : OpenPartialHomeomorph.refl Plane ∈ maximalAtlas I ∞ Plane := chart_mem_maximalAtlas 0
  have he := Coarea.map_chart_volume basis (riemannian hQ hg hs hf) hc
  change (((riemannian hQ hg hs hf).volumeMeasure basis).restrict univ).map id =
    (volume.restrict (univ : Set Plane)).withDensity _ at he
  rw [Measure.restrict_univ,Measure.map_id,Measure.restrict_univ] at he
  rw [he,chartArea]
  apply congrArg (Measure.withDensity volume)
  funext y
  rw [Coarea.density_formula basis (riemannian hQ hg hs hf) hc (mem_univ y),
    Temporal.Interior.coefficients_refl]
  exact congrArg (fun A : Mat 2 => ENNReal.ofReal (√A.det))
    (RicciCoordinates.gram_form (induced Q g f y))

include hQ hf in
theorem area_apply {K : Set Ambient} (hK : MeasurableSet K) :
    area Q g f (P Q f ∩ K) =
      ∫⁻ y in F Q f ⁻¹' K, ENNReal.ofReal (rho Q g f y) := by
  have hm := (smooth hf Q).continuous.measurable
  have hpre : F Q f ⁻¹' (P Q f ∩ K) = F Q f ⁻¹' K := by simp [P]
  rw [area,Measure.map_apply hm ((closed hQ hf).measurableSet.inter hK),hpre,chartArea,withDensity_apply _ (hm hK)]

include hQ hg hb hf hl

theorem area_upper {x : Ambient} {r : ℝ} (hr : 0 < r)
    {K : Set Ambient} (hK : MeasurableSet K) (hk : K ⊆ closedBall x r) :
    area Q g f (P Q f ∩ K) ≤ ENNReal.ofReal (areaBound L * π * r^2) := by
  rw [area_apply hQ hf hK]
  have hi : F Q f ⁻¹' K ⊆ closedBall (foot Q x) r :=
    (preimage_mono hk).trans (disk hQ f x r)
  refine (lintegral_mono' (Measure.restrict_mono_set _ hi)
    (fun y => ENNReal.ofReal_le_ofReal (rho_bounds hQ hg hb hl y).2.1)).trans_eq ?_
  rw [setLIntegral_const,EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.ofReal_mul (mul_nonneg (areaBound_pos L).le Real.pi_pos.le),
    ENNReal.ofReal_mul (areaBound_pos L).le,ENNReal.ofReal_pow hr.le]
  ac_rfl

theorem balls (x : Ambient) {r : ℝ} (hr : 0 < r) :
    area Q g f (P Q f ∩ ball x r) ≤ ENNReal.ofReal (areaBound L * π * r^2) ∧
    area Q g f (P Q f ∩ closedBall x r) ≤ ENNReal.ofReal (areaBound L * π * r^2) ∧
    ENNReal.ofReal (areaBound L * π * r^2) ≤ ENNReal.ofReal (4 * M L * r^2) := by
  refine ⟨area_upper hQ hg hb hf hl hr measurableSet_ball ball_subset_closedBall,
    area_upper hQ hg hb hf hl hr measurableSet_closedBall Subset.rfl,?_⟩
  rw [mul_comm (4:ℝ)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul (areaBound_le L) Real.pi_lt_four.le Real.pi_pos.le
      ((areaBound_pos L).le.trans (areaBound_le L))) (sq_nonneg _))

end Curvature.Initial.EntireGraph
