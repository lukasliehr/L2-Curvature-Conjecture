import Curvature.DivCurl.CompactEstimate
import Curvature.Parabolic.Background.Bochner
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-!
# Compact scalar estimates from a tested divergence inequality

Corollary 135.9, `lem:divcurl:spacetime`, part20.tex lines 2811–2833.
The integration-by-parts test gives a signed integral. Taking its lower
bound uses Cauchy–Schwarz on the derivative error and weighted gradient.
-/

open Filter MeasureTheory

namespace Curvature.DivCurl

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K G R ψ dψ : X → ℝ}

theorem compact_estimate
    (hG : MemLp (fun x => ψ x * G x) 2 μ)
    (hK : MemLp (fun x => ψ x * K x ^ 2) 2 μ)
    (hR : MemLp (fun x => ψ x * R x) 2 μ)
    (hD : MemLp (fun x => dψ x * K x) 2 μ)
    (h :
      let x := lpNorm (fun x => ψ x * G x) 2 μ
      let y := lpNorm (fun x => ψ x * K x ^ 2) 2 μ
      let b := lpNorm (fun x => ψ x * R x) 2 μ
      let d := lpNorm (fun x => dψ x * K x) 2 μ
      x ^ 2 + 1 / 2 * y ^ 2 ≤ 5 / 8 * b ^ 2 + 2 * d * x) :
    CompactEstimate μ K G R ψ dψ := by
  refine ⟨hG, hK, hR, hD, ?_⟩
  let x := lpNorm (fun x => ψ x * G x) 2 μ
  let y := lpNorm (fun x => ψ x * K x ^ 2) 2 μ
  let b := lpNorm (fun x => ψ x * R x) 2 μ
  let d := lpNorm (fun x => dψ x * K x) 2 μ
  let A := d ^ 2 + 5 / 8 * b ^ 2
  have hh : x ^ 2 + 1 / 2 * y ^ 2 ≤ 5 / 8 * b ^ 2 + 2 * d * x := h
  have ha : (x - d) ^ 2 + 1 / 2 * y ^ 2 ≤ A := by unfold A; linarith
  change x ≤ Real.sqrt A + d ∧ y ≤ Real.sqrt (2 * A)
  constructor
  · rw [← sub_le_iff_le_add]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg y]))
  · exact (le_abs_self _).trans (Real.abs_le_sqrt
      (by nlinarith [sq_nonneg (x - d)]))

private theorem lpNorm_two_real {f : X → ℝ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.1]
  simp [Real.sqrt_eq_rpow]

private theorem integral_sq_real {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = lpNorm f 2 μ ^ 2 := by
  rw [lpNorm_two_real hf, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

private theorem integral_error_bound {u v J : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hJ : Integrable J μ) (hj : ∀ x, |J x| ≤ |u x| * |v x|) :
    - (∫ x, J x ∂μ) ≤ lpNorm u 2 μ * lpNorm v 2 μ := by
  obtain ⟨hi, h⟩ := Parabolic.integral_cauchy_schwarz hu hv
  rw [← integral_neg, lpNorm_two_real hu, lpNorm_two_real hv]
  refine (integral_mono hJ.neg hi (fun x => (neg_le_abs (J x)).trans (hj x))).trans ?_
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- Scalar integral form of the compact estimate. `D` is the tested
divergence and `J` the signed error integrand after integration by parts. -/
theorem compact_estimate_of_parts
    (hG : MemLp (fun x => ψ x * G x) 2 μ)
    (hK : MemLp (fun x => ψ x * K x ^ 2) 2 μ)
    (hR : MemLp (fun x => ψ x * R x) 2 μ)
    (hD : MemLp (fun x => dψ x * K x) 2 μ)
    {D J : X → ℝ} (hiD : Integrable D μ) (hiJ : Integrable J μ)
    (hparts : (∫ x, D x ∂μ) = -2 * ∫ x, J x ∂μ)
    (hdiv : ∀ x, (ψ x * G x) ^ 2 + 1 / 2 * (ψ x * K x ^ 2) ^ 2 ≤
      D x + 5 / 8 * (ψ x * R x) ^ 2)
    (hj : ∀ x, |J x| ≤ |dψ x * K x| * |ψ x * G x|) :
    CompactEstimate μ K G R ψ dψ := by
  have hiK := hK.integrable_sq.const_mul (1 / 2 : ℝ)
  have hiR := hR.integrable_sq.const_mul (5 / 8 : ℝ)
  have h := integral_mono (hG.integrable_sq.add hiK) (hiD.add hiR) hdiv
  simp only [Pi.add_apply, integral_add hG.integrable_sq hiK, integral_add hiD hiR,
    integral_const_mul, integral_sq_real hG, integral_sq_real hK, integral_sq_real hR, hparts] at h
  have he := integral_error_bound hD hG hiJ hj
  apply compact_estimate hG hK hR hD
  dsimp only
  linarith

end Curvature.DivCurl
