import Curvature.Optical.Buffer.Assembly.Input
import Curvature.Optical.Buffer.ExteriorCoefficients

/-!
# The exterior fields of the angular assembly

`st:fm115-2:assembly-input`, field (1). The prepared buffer contains the normal prefix with initial
annular bounds starting at eight. Its coefficient theorem gives `|g_t-I| ≤ C_gR^{-1/2}E_R` on
`R ≤ |x| ≤ 2R` for dyadic `R ≥ R_b` and `‖E‖_{ℓ²} ≤ C_eη`. The condition `R_* ≥ (18Λ_gC_gC_e)²`
turns these two bounds into `|g_t-I| ≤ η/(18Λ_g)` for `|x| ≥ R_*`. The increasing phase satisfies
the hypotheses of the exterior phase proposition with affine radius 3/2.
-/

open Set
open scoped ContDiff ENNReal Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Optical.Buffer.AssemblyInput

open Angular (Space Sphere)
open Exterior (radius enlargedEnvelope)
open NormalData (momentum)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A} {P : AssemblyChoices p} {S h η ε : ℝ}
  (D : AssemblyInput P S h η ε) {j : ℕ} {t : ℝ}

/-- The envelope `E_R = e_j+η²R^{-1/2}` at `R = 2^j`. -/
def envelope (j : ℕ) : ℝ := enlargedEnvelope η D.buffer.e j

theorem envelope_nonneg (j : ℕ) : 0 ≤ D.envelope j :=
  Exterior.enlargedEnvelope_nonneg D.buffer.exterior.nonneg j

/-- `‖E‖_{ℓ²} ≤ C_eη` with `C_e = K_e+√2`. -/
theorem envelope_norm : ∃ h : Memℓp D.envelope 2,
    ‖(⟨D.envelope,h⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ≤ P.envelopeCost * η := by
  obtain ⟨h,hb⟩ := P.coefficients.envelope D.buffer.normal_prefix (D.buffer.η_le.trans P.small.2)
  have h₁ : η ^ 2 ≤ η := by nlinarith [D.size.1,D.size.2]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg 2)
  refine ⟨h,hb.trans ?_⟩
  rw [AssemblyChoices.envelopeCost]
  linarith

theorem envelope_le (j : ℕ) : D.envelope j ≤ P.envelopeCost * η := by
  obtain ⟨h,hb⟩ := D.envelope_norm
  exact (le_abs_self _).trans ((lp.norm_apply_le_norm two_ne_zero
    (⟨D.envelope,h⟩ : lp (fun _ : ℕ => ℝ) 2) j).trans hb)

/-- `|g_t-I| ≤ C_gR^{-1/2}E_R` on `R ≤ |x| ≤ 2R` for dyadic `R ≥ R_b`, with the order zero witness
`C_g = B₀`. -/
theorem metric_decay (hj : radius P.jb ≤ radius j) (ht : t ∈ Icc 0 S) {x : Space}
    (hx : x ∈ Exterior.annulus (radius j)) : ‖D.buffer.metricDefect t x‖ ≤
      P.metricCost * radius j ^ (-(1/2:ℝ)) * D.envelope j := by
  have hR := Exterior.radius_pos j
  have h := (D.buffer.coefficient_bounds j 0 hj).1.forms t ht
  have he : (D.buffer.fields D.buffer.e).enlarged η j = radius j ^ (-(1/2:ℝ)) * D.envelope j :=
    Exterior.PhaseScales.enlarged_eq _ _ _
  have h₀ : 0 ≤ P.coef 0 * (radius j ^ (-(1/2:ℝ)) * D.envelope j) :=
    mul_nonneg P.costs_pos.1.le (mul_nonneg (Real.rpow_nonneg hR.le _) (D.envelope_nonneg j))
  have hs : (D.buffer.fields D.buffer.e).spatial t - 1 = D.buffer.metricDefect t :=
    funext fun y => congrArg (· - 1) (D.buffer.fields_spatial D.buffer.e ht y)
  rw [hs,he] at h
  have hd : Weighted.degree (0 : Sobolev.MultiIndex 3) = 0 := by simp [Weighted.degree]
  have h₁ := (scaled_term hR (D.buffer.metricDefect t) hd.le hx).trans (le_self_add.trans h)
  rw [ENNReal.ofReal_le_ofReal_iff h₀,hd,pow_zero,one_mul,
    Sobolev.coordinateDirections_zero] at h₁
  rw [AssemblyChoices.metricCost,mul_assoc]
  exact h₁

/-- Outside the output radius the metric is within `η/(18Λ_g)` of the Euclidean metric. This is the
purpose of the condition `R_* ≥ (18Λ_gC_gC_e)²`. -/
theorem metric_small (ht : t ∈ Icc 0 S) {x : Space} (hx : P.R ≤ ‖x‖) :
    ‖D.buffer.metricDefect t x‖ ≤ η / (18 * P.par.Λ) := by
  have h₁ : 1 ≤ ‖x‖ := by linarith [P.R_bounds]
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near h₁ one_lt_two
  have hR : P.R ≤ radius j := by
    have h : (2:ℝ) ^ P.jR < 2 ^ (j+1) := lt_of_le_of_lt hx hj'
    exact Exterior.Coefficients.radius_mono
      (Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ one_lt_two).mp h))
  have hb : radius P.jb ≤ radius j := by
    have h : radius P.jE ≤ P.R := P.Rext_le
    linarith [P.far,Exterior.radius_pos P.jb]
  have hx' : ‖x‖ ≤ 2 * radius j := by
    rw [pow_succ'] at hj'
    exact hj'.le
  have hm := D.metric_decay hb ht (x := x) ⟨hj,hx'⟩
  have hg := P.costs_pos.1
  have hc : 0 < P.envelopeCost := zero_lt_one.trans_le P.costs_pos.2
  have hΛ : 0 < P.par.Λ := zero_lt_one.trans_le P.par.ellipticity
  let a := 18 * P.par.Λ * P.metricCost * P.envelopeCost
  have ha : 0 < a := by positivity
  have hs : a ≤ √(radius j) := Real.le_sqrt_of_sq_le (P.radius_ge.trans hR)
  have hr : radius j ^ (-(1/2:ℝ)) ≤ a⁻¹ := by
    rw [Real.rpow_neg (Exterior.radius_pos j).le,← Real.sqrt_eq_rpow]
    exact inv_anti₀ ha hs
  calc _ ≤ P.metricCost * radius j ^ (-(1/2:ℝ)) * D.envelope j := hm
    _ ≤ P.metricCost * a⁻¹ * (P.envelopeCost * η) := mul_le_mul
      (mul_le_mul_of_nonneg_left hr hg.le) (D.envelope_le j) (D.envelope_nonneg j) (by positivity)
    _ = _ := by simp only [a]; field_simp

/-- The increasing phase has `p = D_xu₋ ≠ 0`, `∂_tu₋ = n(pᵀg_t⁻¹p)^{1/2}` and the seed `x·ω` for
`|x| > 3/2`. It is an input of Proposition `st:a16-exterior:phase` on the normal prefix. -/
theorem phase_fields : (∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere),
      momentum D.buffer.u t x θ ≠ 0 ∧ HasDerivWithinAt (fun s => D.buffer.u (s,x,θ))
        (D.buffer.slab.n (t,x) * √(Exterior.Star.μ (coefMatrix (D.buffer.slab.slice (t,x)))⁻¹
          (momentum D.buffer.u t x θ))) (Icc 0 S) t) ∧
    (∀ (x : Space) (θ : Sphere), 3/2 < ‖x‖ → D.buffer.u (0,x,θ) = ⟪x,θ.val⟫) ∧
      Exterior.Prefix P.par η (D.buffer.fields D.buffer.e) ∧
        Exterior.PhaseInput (D.buffer.fields D.buffer.e) (3/2) D.buffer.u := by
  refine ⟨fun t ht x θ => ⟨D.buffer.momentum_ne_zero ht x θ,?_⟩,
    fun x θ hx => D.buffer.seed_affine hx.le θ,D.buffer.normal_prefix,D.buffer.phaseInput⟩
  have h := D.buffer.u_equation D.buffer.e ht x θ
  rwa [D.buffer.fields_lapse,D.buffer.fields_spatial D.buffer.e ht] at h

/-- The estimates of Proposition `st:a16-exterior:phase` for dyadic `R ≥ R_*` up to both caps. They
include `p-ω`, `b-1`, the wave symbol with constant `C₆` and `|p-ω| ≤ 1/4` on
`7R/8 ≤ |x| ≤ 9R/4`. -/
theorem phase_estimates (hj : P.R ≤ radius j) :
    (∀ m : ℕ, 1 ≤ m → Exterior.Phase.Pointwise D.buffer.normal_prefix.input D.buffer.phaseInput
      j m (P.C m)) ∧
    Exterior.Phase.Additional D.buffer.normal_prefix.input D.buffer.phaseInput j (P.C 6) :=
  D.buffer.phase_conclusion j (P.Rext_le.trans hj)

end Curvature.Optical.Buffer.AssemblyInput
