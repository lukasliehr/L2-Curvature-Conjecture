import Curvature.Sequence.Holder
import Curvature.DivCurl.Limit

/-!
# Scalar absorption for intrinsic recovery

The first step of `st:a21-intrinsic-recovery:bounds` needs a bound
uniform in the compact cutoff. The algebra below only divides by X³
in the branch X ≥ 1. The interpolation and the passage to the limit
work in the completed measure as well as the original one.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.DivCurl.Recovery

def bound (C D : ℝ) := max 1 (2 * C^2 * (4 + 8*D))

theorem absorb {C D X u : ℝ} (hD : 0 ≤ D)
    (hx : X^2 ≤ C * (1 + u^2 + X)) (hu : u^4 ≤ D * (1 + X)^3) :
    X ≤ bound C D := by
  rcases le_total X 1 with h|h
  · exact h.trans (le_max_left _ _)
  have hp := zero_lt_one.trans_le h
  have ha : (1 + X)^2 ≤ 4 * X^3 := by
    have hh := pow_le_pow_left₀ (by positivity) (show 1+X ≤ 2*X by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg X)]
  have hb : (1 + X)^3 ≤ 8 * X^3 := by
    simpa only [mul_pow,show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_left₀ (by positivity) (show 1+X ≤ 2*X by linarith) 3
  have hq : X^4 ≤ 2*C^2 * ((1+X)^2 + u^4) := by
    have hh := pow_le_pow_left₀ (sq_nonneg X) hx 2
    nlinarith only [hh,sq_nonneg (C * ((1+X) - u^2))]
  have hh : X^4 ≤ 2*C^2 * (4 + 8*D) * X^3 := by
    apply hq.trans
    rw [mul_assoc (2*C^2),add_mul,mul_assoc 8]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add ha (hu.trans ((mul_le_mul_of_nonneg_left hb hD).trans_eq (by ring)))
  rw [pow_succ X 3,mul_comm (X^3)] at hh
  exact (le_of_mul_le_mul_right hh (pow_pos hp _)).trans (le_max_right _ _)

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

theorem four_six {f : A → ℝ} (hf : Measurable f) :
    eLpNorm f 4 μ ^ 4 ≤ eLpNorm f 2 μ * eLpNorm f 6 μ ^ 3 := by
  have h := Sequence.interpolation (μ := μ) (p₀ := 2) (p₁ := 6) (p := 4) hf.norm
    (show (3/4:ℝ) ∈ Icc 0 1 by norm_num) (by
      apply ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness) |>.mp
      rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_div,ENNReal.toReal_div,
        ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofReal (by norm_num)]
      norm_num)
  refine (pow_le_pow_left₀ zero_le h 4).trans_eq ?_
  rw [mul_pow,← ENNReal.rpow_mul_natCast,← ENNReal.rpow_mul_natCast]
  norm_num

theorem limit_bound {p : ℝ≥0∞} {f : A → ℝ} {χ : ℕ → A → ℝ} {C : ℝ≥0∞}
    (hf : Measurable f) (hc : ∀ n, Measurable (χ n))
    (hl : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hb : ∀ᶠ n in atTop, eLpNorm (χ n * f) p μ ≤ C) :
    eLpNorm f p μ ≤ C := by
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => (χ n * f) x) atTop (𝓝 (f x)) :=
    .of_forall fun x => by simpa using (hl x).mul_const (f x)
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => ((hc n).mul hf).aestronglyMeasurable) f ht).trans
      (liminf_le_of_frequently_le hb.frequently)

/-- The uniform scalar estimate for the cutoff step. The derivative
size X can be the sum over a finite list. Only a tail of the sequence
has to satisfy the two a priori inequalities. -/
theorem cutoff_bound {z : A → ℝ} {χ : ℕ → A → ℝ} {X : ℕ → ℝ} {C Z L : ℝ}
    (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (hz : Measurable z) (hc : ∀ n, Measurable (χ n))
    (hχ : ∀ n x, χ n x ∈ Icc (0:ℝ) 1) (hl : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (h₂ : eLpNorm z 2 μ ≤ ENNReal.ofReal Z) (hx : ∀ n, 0 ≤ X n)
    (h₆ : ∀ᶠ n in atTop, eLpNorm (χ n * z) 6 μ ≤ ENNReal.ofReal (L * (1 + X n)))
    (ha : ∀ᶠ n in atTop, X n ^ 2 ≤ C * (1 + (eLpNorm (χ n * z) 4 μ).toReal ^ 2 + X n)) :
    let B := bound C (Z * L^3)
    (∀ᶠ n in atTop, X n ≤ B) ∧
    eLpNorm z 6 μ ≤ ENNReal.ofReal (L * (1+B)) ∧
    eLpNorm z 4 μ ^ 4 ≤ ENNReal.ofReal Z * ENNReal.ofReal (L * (1+B)) ^ 3 ∧
    ∀ g : A → ℝ, Measurable g → (∀ᶠ n in atTop, eLpNorm (χ n * g) 2 μ ≤ ENNReal.ofReal (X n)) →
      eLpNorm g 2 μ ≤ ENNReal.ofReal B := by
  intro B
  have hb : ∀ᶠ n in atTop, X n ≤ B := by
    filter_upwards [h₆,ha] with n hn h
    apply absorb (by positivity : 0 ≤ Z * L^3) h
    have hu : eLpNorm (χ n * z) 2 μ ≤ ENNReal.ofReal Z := by
      refine le_trans (eLpNorm_mono fun x => ?_) h₂
      rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (hχ n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ n x).2
    have ht := (four_six (μ := μ) ((hc n).mul hz)).trans
      (mul_le_mul' hu (pow_le_pow_left₀ zero_le hn 3))
    have ht' := ENNReal.toReal_mono (by finiteness) ht
    have hX := hx n
    rw [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hZ,
      ENNReal.toReal_ofReal (by positivity),mul_pow,← mul_assoc] at ht'
    exact ht'
  have hu : eLpNorm z 6 μ ≤ ENNReal.ofReal (L * (1+B)) := by
    refine limit_bound hz hc hl ?_
    filter_upwards [h₆,hb] with n hn h
    exact hn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hL))
  refine ⟨hb,hu,(four_six hz).trans (mul_le_mul' h₂ (pow_le_pow_left₀ zero_le hu 3)),?_⟩
  intro g hg h
  apply limit_bound hg hc hl
  filter_upwards [h,hb] with n hn hx using hn.trans (ENNReal.ofReal_le_ofReal hx)

end Curvature.DivCurl.Recovery
