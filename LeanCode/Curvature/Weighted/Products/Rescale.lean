import Curvature.Weighted.Products.Localize
import Curvature.Weighted.Products.Gradient

/-!
# Rescaling around a point at weight-dependent radius

`sc:weighted:products` (1). Work at scale `w(x)/4`, so the full
support of the unit cutoff maps inside the ball of radius `w(x)/2`.
The scalar factor `r^(3/2)` cancels exactly against the Jacobian in
the square integral.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Weighted

open Sobolev Mixed

theorem weight_add_le (x y : X) : weight (x + y) ≤ weight x + ‖y‖ := by
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le x y)
  have he : weight x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hw := weight_pos x
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [mul_le_mul_of_nonneg_right (norm_le_weight x) (norm_nonneg y)]⟩

theorem weight_le_one_add (x : X) : weight x ≤ 1 + ‖x‖ := by
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg x]⟩

namespace Pointwise

def radius (x : X) := weight x / 4

theorem radius_pos (x : X) : 0 < radius x := div_pos (weight_pos x) (by norm_num)

def disk : Set X := Metric.closedBall 0 2

theorem disk_compact : IsCompact disk := isCompact_closedBall _ _

def zoom (x y : X) := x + radius x • y

theorem weight_zoom (x : X) {y : X} (hy : y ∈ disk) :
    radius x ≤ weight (zoom x y) ∧ weight (zoom x y) ≤ 6 * radius x := by
  have hh : ‖y‖ ≤ 2 := by simpa [disk, Metric.mem_closedBall] using hy
  have hr := radius_pos x
  have he : weight x = 4 * radius x := by unfold radius; ring
  have hz : ‖radius x • y‖ ≤ radius x * 2 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left hh hr.le
  have hu := weight_add_le x (radius x • y)
  have hl := weight_add_le (x + radius x • y) (-(radius x • y))
  rw [add_neg_cancel_right, norm_neg] at hl
  unfold zoom
  constructor <;> linarith

theorem zoom_exterior (x : X) {ρ : ℝ} (hx : ρ ≤ ‖x‖) :
    MapsTo (zoom x) disk (exterior (ρ / 4 - 2) : Set X) := by
  intro y hy
  have h := (weight_zoom x hy).1
  unfold radius at h
  change ρ / 4 - 2 < ‖zoom x y‖
  linarith [weight_le_one_add (zoom x y), norm_le_weight x]

def comparison (δ : ℝ) (a : Index) : ℝ :=
  (4 : ℝ) ^ (-δ) * (6 : ℝ) ^ |exponent δ a|

theorem comparison_pos (δ : ℝ) (a : Index) : 0 < comparison δ a := by
  unfold comparison
  positivity

theorem multiplier_bound (δ : ℝ) (a : Index) (x : X) {y : X} (hy : y ∈ disk) :
    weight x ^ (-δ) * radius x ^ degree a ≤
      comparison δ a * (radius x ^ (3 / 2 : ℝ) * factor δ a (zoom x y)) := by
  have hr := radius_pos x
  have hw := weight_pos (zoom x y)
  obtain ⟨hl, hu⟩ := weight_zoom x hy
  have hp (p : ℝ) : radius x ^ p ≤ 6 ^ |p| * weight (zoom x y) ^ p := by
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos hw p), ← Real.div_rpow hr.le hw.le,
      show radius x / weight (zoom x y) = (weight (zoom x y) / radius x)⁻¹ by
        rw [inv_div], ← Real.rpow_neg_eq_inv_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le ((one_le_div hr).mpr hl) (neg_le_abs p)).trans
      (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hr).mpr hu) (abs_nonneg _))
  calc
    _ = (4 : ℝ) ^ (-δ) * (radius x ^ (3 / 2 : ℝ) * radius x ^ exponent δ a) := by
      rw [← Real.rpow_add hr, show weight x = 4 * radius x by unfold radius; ring,
        Real.mul_rpow (by norm_num) hr.le, mul_assoc, ← Real.rpow_natCast,
        ← Real.rpow_add hr]
      congr 2
      unfold exponent
      ring
    _ ≤ (4 : ℝ) ^ (-δ) * (radius x ^ (3 / 2 : ℝ) *
        (6 ^ |exponent δ a| * factor δ a (zoom x y))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp _) (by positivity))
        (by positivity)
    _ = _ := by unfold comparison; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {s : ℕ} {f : X → E} {a : Index} {δ : ℝ}

theorem scaled_norm (x : X) (v : X → E) :
    eLpNorm (fun y => radius x ^ (3 / 2 : ℝ) • v (zoom x y)) 2 (volume.restrict disk) =
      eLpNorm v 2 (volume.restrict (zoom x '' disk)) := by
  have hr := radius_pos x
  have hp : (radius x ^ (3 / 2 : ℝ)) ^ 2 = radius x ^ 3 := by
    rw [← Real.rpow_mul_natCast hr.le]
    norm_num
  have hs : ∀ (u : X → E) (S : Set X),
      eLpNorm u 2 (volume.restrict S) ^ 2 = ∫⁻ y in S, ‖u y‖ₑ ^ 2 :=
    fun u S => by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (f := u)
        (μ := volume.restrict S) (p := 2) two_ne_zero
  have he : eLpNorm (fun y => radius x ^ (3 / 2 : ℝ) • v (zoom x y)) 2
      (volume.restrict disk) ^ 2 = eLpNorm v 2 (volume.restrict (zoom x '' disk)) ^ 2 := by
    rw [hs, hs]
    simp_rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hr _).le,
      ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le, mul_pow,
      ← ENNReal.ofReal_pow (Real.rpow_pos_of_pos hr _).le, hp, ofReal_norm]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    unfold zoom
    rw [dilation_lintegral volume x hr disk (fun z => ‖v z‖ₑ ^ 2),
      show finrank ℝ X = 3 by simp [X, Domain], ← mul_assoc, ← ENNReal.ofReal_mul
        (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  exact le_antisymm (le_of_sq_eNorm he.le) (le_of_sq_eNorm he.ge)

def scaled (δ : ℝ) (x : X) (f : X → E) (y : X) : E := weight x ^ (-δ) • f (zoom x y)

theorem local_scaled (hf : LocalSobolev ⊤ s f) (δ : ℝ) (x : X) :
    LocalSobolev ⊤ s (scaled δ x f) :=
  (hf.translated x (radius_pos x)).const_smul _

variable [CompleteSpace E]

theorem scaled_bound (hf : LocalSobolev ⊤ s f) (δ : ℝ) (x : X)
    (hu : MapsTo (zoom x) disk (Ω : Set X)) (ha : degree a ≤ s) :
    eLpNorm (derivative ⊤ a (scaled δ x f)) 2 (volume.restrict disk) ≤
      ENNReal.ofReal (comparison δ a) * weightedNorm Ω s δ f := by
  let v := weightedPartial ⊤ δ a f
  have he : derivative ⊤ a (scaled δ x f) =ᵐ[volume]
      (fun y => weight x ^ (-δ) • radius x ^ degree a • derivative ⊤ a f (zoom x y)) :=
    hf.scaled_derivative _ x (radius_pos x) ha
  have hr := radius_pos x
  have hw := weight_pos x
  have hb : ∀ᵐ y ∂volume.restrict disk, ‖derivative ⊤ a (scaled δ x f) y‖ ≤
      comparison δ a * ‖radius x ^ (3 / 2 : ℝ) • v (zoom x y)‖ := by
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem disk_compact.measurableSet] with y hy h
    unfold v
    rw [hy, norm_smul, norm_smul, norm_smul, weightedPartial, norm_smul,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hw _).le, Real.norm_of_nonneg (pow_pos hr _).le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hr _).le,
      Real.norm_of_nonneg (factor_pos _ _ _).le]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (multiplier_bound δ a x h)
      (norm_nonneg (derivative ⊤ a f (zoom x y)))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hb 2).trans ?_
  rw [scaled_norm]
  apply mul_le_mul_right
  refine (eLpNorm_mono_measure v (Measure.restrict_mono_set _ hu.image_subset)).trans ?_
  have h := hf.weightedPartial_restrict (V := Ω) (δ := δ) le_top ⟨a, mem_indices.mpr ha⟩
  exact (eLpNorm_congr_ae h.symm).trans_le (partial_le_weightedNorm _ _ _ ha)

end Pointwise
end Curvature.Weighted
