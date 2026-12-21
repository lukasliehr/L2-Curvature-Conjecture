import Curvature.Initial.FirstOrder.Basic
import Curvature.Initial.GraphMeasures.Completion
import Curvature.Initial.ProductTrace.Slices

/-!
# Comparing volume, area and product norms

For `st:fd067-1:graph-first-order`, use one coarse factor 8 per
measure change. All comparisons hold for extended norms and the
strip chart has its actual closed end leaves.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.FirstOrder
open Parabolic.Graph (Field Ambient Plane Label Φ form_dot)
open Continuity (times box region dV area a rho)
open GraphMeasures (Data source measurable_box)

def product (b : ℝ) : Measure Label := volume.restrict (box b)

theorem product_eq (b : ℝ) :
    product b = (volume.restrict (times b)).prod (volume : Measure Plane) :=
  (Measure.restrict_prod_eq_prod_univ _).symm

theorem slab_eq (b : ℝ) : ProductTrace.slab (-2) b = product b := by
  rw [product_eq]
  exact congrArg (fun m : Measure ℝ => m.prod (volume : Measure Plane))
    (Measure.restrict_congr_set Ioo_ae_eq_Icc)

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

private theorem eight (h : μ ≤ (8 : ℝ≥0∞) • ν) (hp : 1 ≤ p) (u : X → E) :
    eLpNorm u p μ ≤ 8 * eLpNorm u p ν := by
  refine (eLpNorm_le_of_measure_le_smul h).trans (mul_le_mul_left ?_ _)
  have he : (1 / p).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one,one_div]; exact ENNReal.inv_le_one.mpr hp)
  exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 8) he).trans_eq
    (ENNReal.rpow_one _)

private theorem compare {c : X → ℝ} (hc : ∀ᵐ x ∂μ, 1/8 ≤ c x ∧ c x ≤ 8) :
    μ ≤ (8:ℝ≥0∞) • μ.withDensity (fun x => ENNReal.ofReal (c x)) ∧
    μ.withDensity (fun x => ENNReal.ofReal (c x)) ≤ (8:ℝ≥0∞) • μ := by
  constructor
  · rw [← withDensity_smul' _ _ (by norm_num)]
    refine (withDensity_one (μ := μ)).symm.trans_le (withDensity_mono ?_)
    filter_upwards [hc] with x hx
    change 1 ≤ (8:ℝ≥0∞) * ENNReal.ofReal (c x)
    rw [show (8:ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.one_le_ofReal.mpr (by linarith [hx.1])
  · rw [← withDensity_const]
    exact withDensity_mono (hc.mono fun _ hx =>
      (ENNReal.ofReal_le_ofReal hx.2).trans_eq (by norm_num))

variable {b s : ℝ} {g : Field} {f dt : Label → ℝ} (h : Data b g f dt)
include h

theorem chart_compare : product b ≤ (8:ℝ≥0∞) • source b g f dt ∧
    source b g f dt ≤ (8:ℝ≥0∞) • product b := by
  refine compare (μ := volume.restrict (box b)) (c := fun w => a g f dt w * rho g f w) ?_
  filter_upwards [ae_restrict_mem (measurable_box b)] with w hw
  obtain ⟨hl,hu⟩ := h.lapse w hw
  obtain ⟨hl',hu'⟩ := h.rho_bounds w hw
  constructor <;> nlinarith

theorem ambient_compare : volume ≤ (8:ℝ≥0∞) • dV g ∧ dV g ≤ (8:ℝ≥0∞) • volume := by
  refine compare (c := fun x => √(g x).det) (.of_forall fun x => ?_)
  obtain ⟨hl,hu⟩ := (positive_matrix_bounds (Matrix.isHermitian_iff_isSymm.mp
    (h.definite x).isHermitian) (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) ≤ 2)
    (fun v => by rw [← form_dot]; exact h.bounds _ _)).2.1
  exact ⟨Real.le_sqrt_of_sq_le (by linarith),Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩⟩

theorem area_compare (hs : s ∈ times b) :
    volume ≤ (8:ℝ≥0∞) • area g f s ∧ area g f s ≤ (8:ℝ≥0∞) • volume := by
  refine compare (c := fun y => rho g f (s,y)) (.of_forall fun y => ?_)
  obtain ⟨hl,hu⟩ := h.rho_bounds (s,y) ⟨hs,trivial⟩
  constructor <;> linarith

theorem leaf_upper (hs : s ∈ times b) (hp : 1 ≤ p) (v : Plane → E) :
    eLpNorm v p (area g f s) ≤ 8 * eLpNorm v p volume :=
  eight (area_compare h hs).2 hp v

theorem leaf_lower (hs : s ∈ times b) (hp : 1 ≤ p) (v : Plane → E) :
    eLpNorm v p volume ≤ 8 * eLpNorm v p (area g f s) :=
  eight (area_compare h hs).1 hp v

theorem ambient_upper (hp : 1 ≤ p) (u : Ambient → E) :
    eLpNorm u p (stripVolume b g f) ≤ 8 * eLpNorm u p volume :=
  (eLpNorm_mono_measure u Measure.restrict_le_self).trans (eight (ambient_compare h).2 hp u)

theorem ambient_lower (hp : 1 ≤ p) (u : Ambient → E) :
    eLpNorm u p (volume.restrict (interior (region b f))) ≤
      8 * eLpNorm u p (stripVolume b g f) := by
  apply eight _ hp
  rw [stripVolume,← Measure.restrict_smul]
  exact Measure.restrict_mono interior_subset (ambient_compare h).1

theorem norm_map {u : Ambient → E} (hu : ContinuousOn u (region b f)) (p : ℝ≥0∞) :
    eLpNorm u p (stripVolume b g f) = eLpNorm (u ∘ Φ f) p (source b g f dt) := by
  have hm := hu.aestronglyMeasurable (μ := dV g) h.closed_region.measurableSet
  rw [stripVolume]
  rw [← h.volume_map] at hm ⊢
  exact eLpNorm_map_measure hm
    (h.measurable.mono' (withDensity_absolutelyContinuous _ _))

theorem product_lower {u : Ambient → E} (hu : ContinuousOn u (region b f)) (hp : 1 ≤ p) :
    eLpNorm (u ∘ Φ f) p (product b) ≤ 8 * eLpNorm u p (stripVolume b g f) := by
  rw [norm_map h hu]
  exact eight (chart_compare h).1 hp _

theorem product_upper {u : Ambient → E} (hu : ContinuousOn u (region b f)) (hp : 1 ≤ p) :
    eLpNorm u p (stripVolume b g f) ≤ 8 * eLpNorm (u ∘ Φ f) p (product b) := by
  rw [norm_map h hu]
  exact eight (chart_compare h).2 hp _

theorem product_full {u : Ambient → E} (hu : Continuous u) (hp : 1 ≤ p) :
    eLpNorm (u ∘ Φ f) p (product b) ≤ 64 * eLpNorm u p volume := by
  refine (product_lower h hu.continuousOn hp).trans
    ((mul_le_mul_right (ambient_upper h hp u) 8).trans_eq ?_)
  rw [← mul_assoc]
  norm_num

end Curvature.Initial.FirstOrder
