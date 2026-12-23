import Curvature.Cartan.Remainder.Norms
import Curvature.Cartan.Remainder.Slices
import Curvature.Cartan.Remainder.SourceForm
import Curvature.Recovery.Order.FactorRows

/-!
# Integrability of the differentiated source on a leaf

Steps 1 and 3 of `st:a20-cartan-remainder:window`. On a leaf with the bounds (LB1) of the size `η`
the array `X` is bounded in `L³ ∩ L⁶`, `Y` in `L⁶` and `U` in `L²`. For `TE₀` this follows from the
time bracket, whose products `a TB` and `(k + q) dB` pair the exponents three and six. Then `XU` is
quadratically small in `L^{3/2}` with the pair `6,2`, and the products `UU`, `XYU`, `XXYY`,
`A(dA₀)Y` in `L¹` with the exponents `2,2`, `3,6,2`, `3,3,6,6` and `2,3,6`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Cartan.Remainder

/-! ### Products on a measure space -/

section Products

variable {N : Type*} [MeasurableSpace N] {ν : Measure N}

/-- The norm of a sum with bounds for the summands. -/
theorem norm_add_le_of {ν : Measure N} {a b : N → ℝ} (ha : Measurable a) (hb : Measurable b)
    {p α β : ℝ≥0∞} (hp : 1 ≤ p) (h₁ : eLpNorm a p ν ≤ α) (h₂ : eLpNorm b p ν ≤ β) :
    eLpNorm (fun x => a x + b x) p ν ≤ α + β :=
  (eLpNorm_add_le ha.aestronglyMeasurable hb.aestronglyMeasurable hp).trans (add_le_add h₁ h₂)

/-- Hölder's inequality for a product of two real functions. -/
theorem holder_two {a b : N → ℝ} (ha : Measurable a) (hb : Measurable b) {p q r : ℝ≥0∞}
    (h : q⁻¹ + r⁻¹ = p⁻¹) :
    eLpNorm (fun x => a x * b x) p ν ≤ eLpNorm a q ν * eLpNorm b r ν := by
  have h' := holder_fields (μ := ν) (F := fun _ : Fin 2 => ℝ) Finset.univ
    (v := fun x => a x * b x) (u := ![a,b]) (p := p) (q := ![q,r]) (fun i _ => by
      fin_cases i
      exacts [ha.enorm.aemeasurable,hb.enorm.aemeasurable]) (.of_forall fun x => by
        rw [Fin.prod_univ_two,enorm_mul]
        rfl) (by
          rw [Fin.sum_univ_two]
          exact h)
  rwa [Fin.prod_univ_two] at h'

/-- Interpolation at the exponent three. -/
theorem three_le {u : N → ℝ} (hu : Measurable u) {δ : ℝ≥0∞} (h₂ : eLpNorm u 2 ν ≤ δ)
    (h₆ : eLpNorm u 6 ν ≤ δ) : eLpNorm u 3 ν ≤ δ := by
  have h := interpolation_real (μ := ν) (u := u) hu.norm (p₀ := 2) (p₁ := 6) (p := 3) (θ := 1/2)
    (by norm_num) (by norm_num) ⟨by norm_num,by norm_num⟩ (by norm_num)
  rw [ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at h
  refine h.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h₂ (by norm_num))
    (ENNReal.rpow_le_rpow h₆ (by norm_num))).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

variable {x y u α v : N → ℝ} (hx : Measurable x) (hy : Measurable y) (hu : Measurable u)
  {δ : ℝ≥0∞}
include hx hu

/-- `XU` in `L^{3/2}` -/
theorem flux_norm (x₆ : eLpNorm x 6 ν ≤ δ) (u₂ : eLpNorm u 2 ν ≤ δ) :
    eLpNorm (fun z => x z * u z) (3/2) ν ≤ δ ^ 2 :=
  (holder_two hx hu Recovery.Exponent.six_two).trans ((mul_le_mul' x₆ u₂).trans_eq (sq δ).symm)

include hy

/-- `UU`, `XYU`, `XXYY` and `A(dA₀)Y` in `L¹` -/
theorem source_norm (hα : Measurable α) (hv : Measurable v) (x₃ : eLpNorm x 3 ν ≤ δ)
    (y₆ : eLpNorm y 6 ν ≤ δ) (u₂ : eLpNorm u 2 ν ≤ δ) (α₂ : eLpNorm α 2 ν ≤ δ)
    (v₃ : eLpNorm v 3 ν ≤ δ) :
    eLpNorm (fun z => u z ^ 2 + x z * y z * u z + x z ^ 2 * y z ^ 2 + α z * v z * y z) 1 ν ≤
      δ ^ 2 + δ ^ 3 + δ ^ 4 + δ ^ 3 := by
  have h₂ : (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 1⁻¹ := by rw [ENNReal.inv_two_add_inv_two,inv_one]
  have hxy : eLpNorm (fun z => x z * y z) 2 ν ≤ δ ^ 2 :=
    (holder_two hx hy Recovery.Exponent.three_six).trans
      ((mul_le_mul' x₃ y₆).trans_eq (sq δ).symm)
  have hvy : eLpNorm (fun z => v z * y z) 2 ν ≤ δ ^ 2 :=
    (holder_two hv hy Recovery.Exponent.three_six).trans
      ((mul_le_mul' v₃ y₆).trans_eq (sq δ).symm)
  have k₁ : eLpNorm (fun z => u z ^ 2) 1 ν ≤ δ ^ 2 := by
    rw [square_norm,one_mul]
    exact pow_le_pow_left' u₂ 2
  have k₂ : eLpNorm (fun z => x z * y z * u z) 1 ν ≤ δ ^ 3 :=
    (holder_two (hx.mul hy) hu h₂).trans ((mul_le_mul' hxy u₂).trans_eq (by ring))
  have k₃ : eLpNorm (fun z => x z ^ 2 * y z ^ 2) 1 ν ≤ δ ^ 4 := by
    simp only [← mul_pow]
    rw [square_norm,one_mul]
    exact (pow_le_pow_left' hxy 2).trans_eq (by ring)
  have k₄ : eLpNorm (fun z => α z * v z * y z) 1 ν ≤ δ ^ 3 := by
    simp only [mul_assoc]
    exact (holder_two hα (hv.mul hy) h₂).trans ((mul_le_mul' α₂ hvy).trans_eq (by ring))
  have m₁ := (hu.pow_const 2).aestronglyMeasurable (μ := ν)
  have m₂ := ((hx.mul hy).mul hu).aestronglyMeasurable (μ := ν)
  have m₃ := ((hx.pow_const 2).mul (hy.pow_const 2)).aestronglyMeasurable (μ := ν)
  have m₄ := ((hα.mul hv).mul hy).aestronglyMeasurable (μ := ν)
  refine (eLpNorm_add_le ((m₁.add m₂).add m₃) m₄ le_rfl).trans (add_le_add ?_ k₄)
  refine (eLpNorm_add_le (m₁.add m₂) m₃ le_rfl).trans (add_le_add ?_ k₃)
  exact (eLpNorm_add_le m₁ m₂ le_rfl).trans (add_le_add k₁ k₂)

end Products

end Curvature.Cartan.Remainder
