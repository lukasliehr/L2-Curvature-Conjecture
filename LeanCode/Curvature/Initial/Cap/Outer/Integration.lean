import Curvature.Initial.Cap.Outer.Rows
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Integrating the exterior decay

Lemma `st:fd096-3:outer-integrals`. The pointwise estimate at
each real scale gives an integrable square in space and on every
smooth entire graph. The graph comparison only uses its slope
bound and the ambient metric comparison. The graph may have
either orientation, with no bound on its height.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology Real ENNReal
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Parabolic.Graph (Field Plane point_norm_sq)
open Angular (Sphere)
open RicciCoordinates (Mat)
open CapArea (Frame)
open Inversion (Seed)
open EntireGraph (area chartArea rho)

theorem measurable_region : MeasurableSet region :=
  measurableSet_le measurable_const measurable_norm

theorem weight_continuous {E : Type*} [NormedAddCommGroup E] :
    Continuous (weight : E → ℝ) :=
  (continuous_const.add (continuous_norm.pow 2)).inv₀ fun x =>
    (by positivity : 0 < 1 + ‖x‖^2).ne'

theorem weight_mem (n : ℕ) (hn : n ≤ 3) :
    MemLp (weight : Sobolev.Domain n → ℝ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm weight_continuous.aestronglyMeasurable).mpr ?_
  have hi : Integrable (fun x : Sobolev.Domain n => ((1:ℝ) + ‖x‖^2)^(-(4:ℝ)/2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by
      rw [finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : n < 4))
  refine hi.congr (.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs,sq_abs,weight,show -(4:ℝ)/2 = -2 by norm_num,
    Real.rpow_neg (by positivity),Real.rpow_two,inv_pow]

def mass (n : ℕ) := (eLpNorm (weight : Sobolev.Domain n → ℝ) 2 volume).toReal

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n := ENNReal.toReal_nonneg

theorem mass_eq (n : ℕ) (hn : n ≤ 3) :
    eLpNorm (weight : Sobolev.Domain n → ℝ) 2 volume = ENNReal.ofReal (mass n) :=
  (ENNReal.ofReal_toReal (weight_mem n hn).2.ne).symm

theorem restrict_bound {E : Type*} [NormedAddCommGroup E] {f : X → E} {C : ℝ}
    (hf : ∀ x ∈ region, ‖f x‖ ≤ C * weight x) (μ : Measure X) :
    eLpNorm f 2 (μ.restrict region) ≤ ENNReal.ofReal C * eLpNorm weight 2 μ := by
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := C) ?_ 2)
    (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
  filter_upwards [ae_restrict_mem measurable_region] with x hx
  rw [Real.norm_of_nonneg (weight_pos x).le]
  exact hf x hx

theorem weight_graph {G : Field} (hg : ∀ x, G x ∈ admissible)
    {Q : Mat 3} (hQ : Qᵀ * Q = 1) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ y, ‖fderiv ℝ f y‖ ≤ 1/2) :
    eLpNorm weight 2 (area Q G f) ≤ ENNReal.ofReal (4 * mass 2) := by
  have hh : chartArea Q G f ≤ (4:ℝ≥0∞) • volume := by
    rw [chartArea,← withDensity_const]
    refine withDensity_mono (.of_forall fun y => ?_)
    have he := EntireGraph.rho_bounds hQ (fun x => admissible_pos (hg x))
      (fun x => (hg x).2) hs y
    have hu : rho Q G f y ≤ 4 :=
      he.2.1.trans (he.2.2.trans (by norm_num [EntireGraph.M]))
    exact (ENNReal.ofReal_le_ofReal hu).trans_eq (by norm_num)
  rw [area,eLpNorm_map_measure weight_continuous.aestronglyMeasurable
    (EntireGraph.smooth hf Q).continuous.aemeasurable]
  have hw (y : Plane) : ‖weight (EntireGraph.F Q f y)‖ ≤ ‖weight y‖ := by
    rw [Real.norm_of_nonneg (weight_pos _).le,Real.norm_of_nonneg (weight_pos _).le,
      weight,EntireGraph.F,Local.norm_map hQ,point_norm_sq,weight]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (add_le_add_right (le_add_of_nonneg_right (sq_nonneg _)) _)
  refine (eLpNorm_mono hw).trans ((eLpNorm_le_of_measure_le_smul hh).trans ?_)
  rw [smul_eq_mul,mass_eq 2 (by decide),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_ofNat]
  exact mul_le_mul_left ((ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 4)
    (by norm_num : (1/(2:ℝ≥0∞)).toReal ≤ 1)).trans_eq (ENNReal.rpow_one _)) _

variable {G k : Field} {u : Seed} {C η : ℝ} {w : Sphere}
    (h : Compare G k u C η) (hG : ∀ x, G x ∈ admissible) (hc : 0 ≤ C) (hη : 0 ≤ η)

include h hG hc hη

theorem Compare.volume_bound (b : Frame w) :
    eLpNorm (F b (actual G k u)) 2 (volume.restrict region) ≤
      ENNReal.ofReal (arrayCost C * mass 3 * η) := by
  refine (restrict_bound (fun _ hx => h.F_bound hG hc hη b hx) volume).trans_eq ?_
  rw [mass_eq 3 le_rfl,← ENNReal.ofReal_mul (mul_nonneg (arrayCost_nonneg hc) hη),
    mul_right_comm (arrayCost C)]

theorem Compare.graph_bound (b : Frame w) {Q : Mat 3} (hQ : Qᵀ * Q = 1)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hs : ∀ y, ‖fderiv ℝ f y‖ ≤ 1/2) :
    eLpNorm (F b (actual G k u)) 2 ((area Q G f).restrict region) ≤
      ENNReal.ofReal (arrayCost C * (4 * mass 2) * η) := by
  refine (restrict_bound (fun _ hx => h.F_bound hG hc hη b hx) _).trans
    ((mul_le_mul_right (weight_graph hG hQ hf hs) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (mul_nonneg (arrayCost_nonneg hc) hη),
    mul_right_comm (arrayCost C)]

end Curvature.Initial.Cap.Outer
