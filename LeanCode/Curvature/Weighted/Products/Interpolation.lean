import Curvature.Weighted.Products.Gradient
import Curvature.Sobolev.Three

/-!
# Weighted first-order interpolation and multiplication

`sc:weighted:products` (4) and (5). All exponents, norm powers and
constants are explicit. The interpolation identity uses nonnegative
powers, including at the zero field.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace Curvature.Weighted
open Sobolev

private theorem size_power (f : X → ℝ≥0∞) {p a : ℝ} (ha : 0 < a) :
    size volume (p / a) (fun x => f x ^ a) = size volume p f ^ a := by
  simp only [size, ← ENNReal.rpow_mul, mul_div_cancel₀ _ ha.ne']
  rw [show (1 : ℝ) / (p / a) = 1 / p * a by rw [div_div_eq_mul_div, one_mul, div_mul_eq_mul_div,
    one_mul]]

section Interpolate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {t θ r : ℝ}

private theorem interpolate_point (t : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) (f : X → E) (x : X) :
    ‖powWeight (t - θ) f x‖ₑ = ‖powWeight (t - 1) f x‖ₑ ^ θ *
      ‖powWeight t f x‖ₑ ^ ((1 : ℝ) - θ) := by
  have hw := weight_pos x
  have ha := sub_pos.mpr hθ'
  simp only [← ofReal_norm]
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθ.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [powWeight_norm]
  rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow (by positivity) (norm_nonneg _),
    ← Real.rpow_mul hw.le, ← Real.rpow_mul hw.le, mul_mul_mul_comm,
    ← Real.rpow_add hw, ← Real.rpow_add_of_nonneg (norm_nonneg _) hθ.le ha.le,
    add_sub_cancel, Real.rpow_one]
  rw [show (t - 1) * θ + t * (1 - θ) = t - θ by ring]

theorem powWeight_interpolate (h₂ : MemLp (powWeight (t - 1) f) 2)
    (h₆ : MemLp (powWeight t f) 6)
    (hθ : 0 < θ) (hθ' : θ < 1) (hr : 1 ≤ r)
    (hp : r < 2 / θ) (hq : r < 6 / (1 - θ))
    (he : 1 / r = 1 / (2 / θ) + 1 / (6 / (1 - θ))) :
    eLpNorm (powWeight (t - θ) f) (ENNReal.ofReal r) volume ≤
      eLpNorm (powWeight (t - 1) f) 2 volume ^ θ *
      eLpNorm (powWeight t f) 6 volume ^ ((1 : ℝ) - θ) := by
  have hpw := size_product_le hr hp hq he
    (h₂.1.enorm.pow_const θ) (h₆.1.enorm.pow_const (1 - θ))
  rw [size_power _ hθ, size_power _ (sub_pos.mpr hθ'), size_enorm _ (by norm_num),
    size_enorm _ (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at hpw
  rw [← size_enorm _ (zero_lt_one.trans_le hr)]
  simpa only [interpolate_point t hθ hθ' f, Pi.mul_apply, size] using hpw

end Interpolate

/-- The factor on the right of the L⁶ inequality. -/
def firstA {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (f : X → E) : ℝ≥0∞ :=
  let t := firstWeight δ
  ENNReal.ofReal S₃ * (eLpNorm (powWeight t (gradient ⊤ f)) 2 volume +
    ENNReal.ofReal |t| * eLpNorm (powWeight (t - 1) f) 2 volume)

def sixConstant (δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal S₃ * (1 + ENNReal.ofReal |firstWeight δ|)

def fourConstant (δ : ℝ) : ℝ≥0∞ :=
  sixConstant δ ^ (3 / 4 : ℝ)

theorem sixConstant_lt_top (δ : ℝ) : sixConstant δ < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)

theorem fourConstant_lt_top (δ : ℝ) : fourConstant δ < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (by norm_num) (sixConstant_lt_top δ).ne

section Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : X → E} {δ : ℝ}

theorem MemWeighted.six (hf : MemWeighted ⊤ 1 δ f) :
    MemLp (powWeight (firstWeight δ) f) 6 ∧
      eLpNorm (powWeight (firstWeight δ) f) 6 volume ≤ firstA δ f := by
  obtain ⟨hd, hm, hb⟩ := hf.powWeight_gradient
  have h := sobolev_three hd hm (.inr (by
    change MemLp (fun x => (weight x)⁻¹ • powWeight (firstWeight δ) f x) 2
    rw [powWeight_div]
    exact hf.zero_mem))
  exact ⟨h.1, h.2.trans (mul_le_mul_right hb _)⟩

theorem MemWeighted.firstA_bound (hf : MemWeighted ⊤ 1 δ f) :
    firstA δ f ≤ sixConstant δ * weightedNorm ⊤ 1 δ f := by
  unfold firstA sixConstant
  dsimp only
  rw [mul_assoc, add_mul, one_mul]
  exact mul_le_mul_right (add_le_add hf.gradient_bound (mul_le_mul_right hf.zero_bound _)) _

theorem MemWeighted.three (hf : MemWeighted ⊤ 1 δ f) :
    let t := firstWeight δ
    eLpNorm (powWeight (t - 1 / 2) f) 3 volume ≤
      eLpNorm (powWeight (t - 1) f) 2 volume ^ (1 / 2 : ℝ) *
      firstA δ f ^ (1 / 2 : ℝ) := by
  have h := powWeight_interpolate (r := 3) (θ := 1 / 2) hf.zero_mem hf.six.1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [ENNReal.ofReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  exact h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hf.six.2 (by norm_num)) _)

theorem MemWeighted.four (hf : MemWeighted ⊤ 1 δ f) :
    let t := firstWeight δ
    eLpNorm (powWeight (t - 1 / 4) f) 4 volume ≤
      eLpNorm (powWeight (t - 1) f) 2 volume ^ (1 / 4 : ℝ) *
      firstA δ f ^ (3 / 4 : ℝ) := by
  have h := powWeight_interpolate (r := 4) (θ := 1 / 4) hf.zero_mem hf.six.1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [ENNReal.ofReal_ofNat, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
  exact h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hf.six.2 (by norm_num)) _)

theorem MemWeighted.four_bound (hf : MemWeighted ⊤ 1 δ f) :
    eLpNorm (powWeight (firstWeight δ - 1 / 4) f) 4 volume ≤
      fourConstant δ * weightedNorm ⊤ 1 δ f := by
  refine hf.four.trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow hf.zero_bound (by norm_num : (0 : ℝ) ≤ 1 / 4))
    (ENNReal.rpow_le_rpow hf.firstA_bound (by norm_num : (0 : ℝ) ≤ 3 / 4))).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_left_comm, ← ENNReal.rpow_add_of_nonneg
    _ _ (by norm_num) (by norm_num), show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  rfl

theorem MemWeighted.four_mem (hf : MemWeighted ⊤ 1 δ f) :
    MemLp (powWeight (firstWeight δ - 1 / 4) f) 4 := by
  have hm : AEStronglyMeasurable f volume := by
    rw [← vol_top]
    exact hf.1.localL2.aestronglyMeasurable
  exact ⟨(powWeight_smooth _).continuous.aestronglyMeasurable.smul hm,
    hf.four_bound.trans_lt (ENNReal.mul_lt_top (fourConstant_lt_top _) hf.2)⟩

end Weighted

/-- Constant for the two first-order factors. -/
def oneOne (δ γ : ℝ) := fourConstant δ * fourConstant γ

theorem oneOne_lt_top (δ γ : ℝ) : oneOne δ γ < ⊤ :=
  ENNReal.mul_lt_top (fourConstant_lt_top δ) (fourConstant_lt_top γ)

variable {𝕜 : Type*} [RCLike 𝕜] {u v : X → 𝕜} {δ γ : ℝ}

theorem factor_mul (a b : ℝ) (u v : X → 𝕜) :
    powWeight (a + b) (u * v) = powWeight a u * powWeight b v := by
  funext x
  rw [Pi.mul_apply, powWeight, Pi.mul_apply, powWeight, powWeight, Real.rpow_add (weight_pos x),
    mul_smul, smul_mul_assoc, mul_smul_comm]

theorem MemWeighted.mul_one_one (hu : MemWeighted ⊤ 1 δ u) (hv : MemWeighted ⊤ 1 γ v) :
    MemL2Weight ⊤ (δ + γ) (u * v) ∧
      weightedNorm ⊤ 0 (δ + γ) (u * v) ≤
        oneOne δ γ * weightedNorm ⊤ 1 δ u * weightedNorm ⊤ 1 γ v := by
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have he : (fun x => factor (δ + γ) 0 x • (u * v) x) =
      powWeight (firstWeight δ - 1 / 4) u * powWeight (firstWeight γ - 1 / 4) v := by
    rw [← factor_mul]
    have h : exponent (δ + γ) 0 = firstWeight δ - 1 / 4 + (firstWeight γ - 1 / 4) := by
      simp only [exponent, degree_zero, Nat.cast_zero, firstWeight]
      ring
    simp only [factor, h]
    rfl
  rw [memL2Weight_iff, weightedNorm_zero, vol_top, he]
  refine ⟨hv.four_mem.mul hu.four_mem, ?_⟩
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
    hv.four_mem.1 hu.four_mem.1).trans ((mul_le_mul' hu.four_bound hv.four_bound).trans_eq ?_)
  unfold oneOne
  ac_rfl

end Curvature.Weighted
