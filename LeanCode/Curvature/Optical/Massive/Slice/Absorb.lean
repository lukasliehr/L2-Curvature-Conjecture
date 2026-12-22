import Curvature.Optical.Massive.Slice.Localized

/-!
# Uniform smallness in the slice estimate

First absorb the local supremum in a real inequality, before
taking any countable cover. Then use the resulting bound on the
whole plane in the original equation. None of these inequalities
requires a positive input norm.
-/

noncomputable section

namespace Curvature.Optical.Massive.Slice

def threshold (L K : ℝ) := (2 * (L * (2*K+1)))⁻¹

def topCost (L K R B : ℝ) := 2 * (L * (2 + 2 * (R + K * (2+B)*2)))

def gradCost (K C T : ℝ) := 2 * (2*C + K * (T+2))

def totalCost (L K C T : ℝ) := L * (2 + gradCost K C T + T) + gradCost K C T

variable {L K R B η M x y F u v C T : ℝ}

theorem threshold_pos (hl : 1 ≤ L) (hk : 0 ≤ K) : 0 < threshold L K := by
  unfold threshold
  positivity

theorem topCost_nonneg (hl : 1 ≤ L) (hk : 0 ≤ K) (hr : 0 ≤ R) (hb : 1 ≤ B) :
    0 ≤ topCost L K R B := by
  unfold topCost
  positivity

theorem absorb (hl : 1 ≤ L) (hk : 0 ≤ K) (hb : 1 ≤ B) (hη : η ≤ 1)
    (hs : η ≤ threshold L K) (hx : 0 ≤ x) (hu : 0 ≤ u) (hf : F ≤ 2*M)
    (hu' : u ≤ (2+B)*F) (hv : v ≤ 2 * (R*M + K*η*(x + u)))
    (hx' : x ≤ L * (F + v + η*x)) :
    x ≤ topCost L K R B * M := by
  have h₁ : 2 * (L * (2*K+1)) * η ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2 * (L * (2*K+1)))).mp (by rw [one_div]; exact hs)
  have h₂ : u ≤ (2+B)*(2*M) := hu'.trans (mul_le_mul_of_nonneg_left hf (by positivity))
  have h₃ : K * (η*u) ≤ K * ((2+B)*(2*M)) :=
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hu hη).trans h₂) hk
  have h₄ : F + v + η*x ≤
      (2 + 2 * (R + K * (2+B)*2)) * M + (2*K+1)*η*x := by
    linarith only [hf,hv,h₃]
  have h₅ := hx'.trans (mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans hl))
  unfold topCost
  linarith only [h₅,mul_le_mul_of_nonneg_right h₁ hx]

theorem finish (hl : 1 ≤ L) (hk : 0 ≤ K) (hη : η ≤ 1)
    (hx : 0 ≤ x) (hf : 0 ≤ F) (hf' : F ≤ 2*M) (ht : x ≤ T*M)
    (hv : v ≤ 2 * (2*C*M + K*η*(x + F))) (hy : y ≤ L * (F + v + η*x)) :
    y + v ≤ totalCost L K C T * M := by
  have h₁ : K * (η*(x+F)) ≤ K * (T*M + 2*M) :=
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (add_nonneg hx hf) hη).trans
      (add_le_add ht hf')) hk
  have h₂ : v ≤ gradCost K C T * M := by
    unfold gradCost
    linarith only [h₁,hv]
  have h₃ := (mul_le_of_le_one_left hx hη).trans ht
  have h₄ := hy.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hf' h₂) h₃)
    (zero_le_one.trans hl))
  unfold totalCost
  linarith only [h₂,h₄]

theorem sourceCost_nonneg (hC : 1 ≤ C) (hB : 1 ≤ B) : 0 ≤ sourceCost C B := by
  have h := Graph.Perturbation.scalarCost_pos
  unfold sourceCost
  positivity

theorem curvatureCost_nonneg {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {C₀ : ℝ} (hC : 1 ≤ C₀) (D : Block W) :
    0 ≤ curvatureCost C₀ D := by
  have h := scalarCost_nonneg (zero_le_one.trans hC)
  unfold curvatureCost vectorCost
  positivity

end Curvature.Optical.Massive.Slice
