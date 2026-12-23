import Curvature.Optical.FixedFace.Cap.Multiplier

/-!
# Combinations of smooth sections with coefficients of order one half

For `st:fd109-1:energy-initial`. A finite sum `∑ g_j M_j` of smooth sections with bounded lengths
and derivatives in L⁴ has a geometric half-order norm bounded by the sum of the Fourier norms of
the coefficients. Two pointwise bounds for the gradients along the frame directions give the L⁴
bound from an L⁴ bound of one scalar function.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Optical.FixedFace.CapBundle

open Heat.Plane (X)
open Interpolation (Pair)
open ShortNull (flatHalf)

variable {K : ℝ} {ι : Type*} [Fintype ι] (B : CapBundle K ι)

local notation "μ" => B.plane.μ

theorem half_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : X → EuclideanSpace ℝ ι}
    (h : B.half p f < ⊤) : MemLp f 2 μ := by
  by_contra hf
  rw [B.half_top hf] at h
  exact lt_irrefl _ h

theorem half_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] : B.half p (fun _ => 0) = 0 := by
  have h : MemLp (fun _ : X => (0 : EuclideanSpace ℝ ι)) 2 μ := MemLp.zero
  rw [B.half_of_memLp h,show h.toLp _ = 0 from MemLp.toLp_zero h]
  exact (B.pair p).size_zero _

/-- The constant for sections of length at most a with `‖∇M‖_{L⁴} ≤ m`. -/
def mulCost (K a m : ℝ) : ℝ :=
  K ^ 2 * (1 + 3 * a + 8 * m) * √(Curvature.Interpolation.c (1/2))

theorem mulCost_pos {K a m : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (hm : 0 ≤ m) : 0 < mulCost K a m := by
  have h₁ : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have h₂ := Real.sqrt_pos.mpr (Curvature.Interpolation.c_pos h₁)
  have h₃ : 0 < K := zero_lt_one.trans_le hK
  unfold mulCost
  positivity

/-- A combination of smooth sections with half-order coefficients. -/
theorem half_sum {J : Type*} [Fintype J] {M : J → X → EuclideanSpace ℝ ι}
    (hM : ∀ j, ContDiff ℝ ∞ (M j)) {a m : ℝ} (ha₀ : 0 ≤ a) (ha : ∀ j x, ‖M j x‖ ≤ a) (hm : 0 ≤ m)
    (hg : ∀ j, eLpNorm (B.gradient (M j)) 4 μ ≤ ENNReal.ofReal m) (g : J → X → ℝ) :
    B.half 2 (fun x => ∑ j, g j x • M j x) ≤
      ENNReal.ofReal (mulCost K a m) * ∑ j, flatHalf (g j) := by
  classical
  have hc := mulCost_pos B.plane.one_le ha₀ hm
  by_cases h : ∑ j, flatHalf (g j) = ⊤
  · rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    exact le_top
  have hf (j) : B.half 2 (fun x => g j x • M j x) ≤
      ENNReal.ofReal (mulCost K a m) * flatHalf (g j) := B.half_mul (hM j) (ha j) hm (hg j) (g j)
  have ht (j) : flatHalf (g j) < ⊤ :=
    (Finset.single_le_sum (f := fun j => flatHalf (g j)) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans_lt (lt_top_iff_ne_top.mpr h)
  have hj (j) : MemLp (fun x => g j x • M j x) 2 μ :=
    B.half_memLp ((hf j).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ht j)))
  have hs (s : Finset J) : MemLp (fun x => ∑ j ∈ s, g j x • M j x) 2 μ ∧
      B.half 2 (fun x => ∑ j ∈ s, g j x • M j x) ≤
        ENNReal.ofReal (mulCost K a m) * ∑ j ∈ s, flatHalf (g j) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,mul_zero]
      exact ⟨MemLp.zero,B.half_zero.le⟩
    | insert j s hjs h =>
      simp only [Finset.sum_insert hjs,mul_add]
      exact ⟨(hj j).add h.1,(B.half_add (hj j) h.1).trans (add_le_add (hf j) h.2)⟩
  exact (hs Finset.univ).2

/-- The gradient in L⁴ from a bound in both frame directions. -/
theorem gradient_four {M : X → EuclideanSpace ℝ ι} {G : X → ℝ} {b : ℝ}
    (h : ∀ x a, ‖B.gradient M x a‖ ≤ G x) (hG : eLpNorm G 4 μ ≤ ENNReal.ofReal b) :
    eLpNorm (B.gradient M) 4 μ ≤ ENNReal.ofReal (2 * b) := by
  have hn (x : X) : 0 ≤ G x := (norm_nonneg _).trans (h x 0)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := G) (c := 2) (.of_forall fun x => ?_) 4).trans ?_
  · rw [Real.norm_of_nonneg (hn x)]
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg zero_le_two (hn x)) |>.2
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
    have h₀ := pow_le_pow_left₀ (norm_nonneg _) (h x 0) 2
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (h x 1) 2
    nlinarith only [h₀,h₁,sq_nonneg (G x)]
  · rw [ENNReal.ofReal_mul zero_le_two]
    exact mul_le_mul_right hG _

end Curvature.Optical.FixedFace.CapBundle
