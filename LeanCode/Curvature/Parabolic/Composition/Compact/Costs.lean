import Curvature.Parabolic.Composition.Compact.Size

/-!
# Constants for the derivative recurrence

Each of the three slots of the next norm costs at most one spatial
term and three jet terms. A difference of jet terms uses two products
and a constant multiplier. The radius is charged only once per step.
-/

open Set Filter MeasureTheory
open scoped ENNReal Real InnerProductSpace SchwartzMap LineDeriv
noncomputable section

namespace Curvature.Parabolic.Composition.Compact

open Sobolev (Domain axis)
open Sobolev.Product (size size_nonneg size_mono size_zero size_succ_sq jet dot c c_nonneg)

def factor : ℕ → ℝ
  | 0 => 4 + 2 * √π
  | k+1 => 30 * B * factor k

theorem one_le_factor (k : ℕ) : 1 ≤ factor k := by
  induction k with
  | zero => rw [factor]; linarith [Real.sqrt_nonneg π]
  | succ k ih =>
    rw [factor]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) one_le_B) ih

def budget (k : ℕ) (A r R : ℝ) := factor k * A * (1+r) * (1+R)^k

theorem budget_succ (k : ℕ) (A r R : ℝ) :
    budget (k+1) A r R = 30 * B * (budget k A r R * (1+R)) := by
  rw [budget,budget,factor,pow_succ]
  ring

variable {k : ℕ} {A r R M : ℝ}

theorem le_budget (k : ℕ) (hA : 0 ≤ A) (hr : 0 < r) (hR : 0 < R) : A ≤ budget k A r R := by
  have hh : 1 ≤ 1 + R := by linarith
  calc
    A ≤ factor k * A := le_mul_of_one_le_left hA (one_le_factor k)
    _ ≤ factor k * A * (1+r) := le_mul_of_one_le_right
      (mul_nonneg (zero_le_one.trans (one_le_factor _)) hA) (by linarith)
    _ ≤ _ := le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg (zero_le_one.trans (one_le_factor _)) hA) (by positivity))
      (one_le_pow₀ hh)

theorem enlarge (hm : 0 ≤ M) (hR : 0 < R) : M ≤ M * (1+R) :=
  le_mul_of_one_le_right hm (by linarith)

theorem radius (hm : 0 ≤ M) (R : ℝ) : M * R ≤ M * (1+R) :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hm

theorem step (u : 𝓢(Domain 2,ℝ)) (d : Fin 2 → 𝓢(Domain 2,ℝ))
    (v : Fin 2 → Fin 3 → 𝓢(Domain 2,ℝ))
    (he : ∀ i, jet u (some i) = d i + ∑ a, v i a)
    (hu : size k u ≤ M) (hd : ∀ i, size k (d i) ≤ M)
    (hv : ∀ i a, size k (v i a) ≤ 3 * B * M) :
    size (k+1) u ≤ 30 * B * M := by
  have hm := (size_nonneg _ _).trans hu
  have hb : M ≤ B * M := le_mul_of_one_le_left hm one_le_B
  refine (size_succ (M := 10 * B * M) u (hu.trans ?_) (fun i => ?_)).trans_eq (by ring)
  · linarith
  rw [he]
  refine (size_add _ _ _).trans ((add_le_add (hd i) (size_three (v i) (hv i))).trans ?_)
  linarith

end Curvature.Parabolic.Composition.Compact
