import Curvature.Hilbert.Commuted

/-!
# Numerical lapse recursion

All previous positive orders occur through `Fin m`. The two
enumerations in `height` put the derivative on the lapse at
orders `i+1` and `m-i`, respectively. This keeps the recursion
valid at zero sizes and independent of the metric and time.
-/

open scoped Real
noncomputable section

namespace Curvature.ClassicalLapse
open Hilbert

def point (S Q : ℝ) := (S + 4*S^2) * Q

def height (P Q : ℝ) (m : ℕ) (B : Fin m → ℝ) : ℝ :=
  (2:ℝ)^m * Q * P +
    (∑ i : Fin m, (m.choose (i.val+1) : ℝ) *
      ((2:ℝ)^(m-(i.val+1)) * P^2 * B i)) +
    Commuted.constant m * ∑ i : Fin m, 9 * P * B (Fin.rev i)

def lapseTwo (S Q : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => Q
  | m+2 => √(2 * height (point S Q) Q (m+1)
      (fun i => lapseTwo S Q (i.val+1)) * lapseTwo S Q (m+1))
termination_by m => m
decreasing_by all_goals omega

def lapseSup (S Q : ℝ) (j : ℕ) := S * lapseTwo S Q (j+1) + 4*S^2 * lapseTwo S Q (j+2)

variable {S Q S' Q' : ℝ}

theorem point_nonneg (hS : 0 ≤ S) (hQ : 0 ≤ Q) : 0 ≤ point S Q := by
  unfold point
  positivity

theorem lapseTwo_nonneg (S : ℝ) (hQ : 0 ≤ Q) (j : ℕ) : 0 ≤ lapseTwo S Q j := by
  match j with
  | 0 => rw [lapseTwo]
  | 1 => rw [lapseTwo]; exact hQ
  | m+2 => rw [lapseTwo]; exact Real.sqrt_nonneg _

theorem lapseSup_nonneg (hS : 0 ≤ S) (hQ : 0 ≤ Q) (j : ℕ) : 0 ≤ lapseSup S Q j :=
  add_nonneg (mul_nonneg hS (lapseTwo_nonneg S hQ _))
    (mul_nonneg (by positivity) (lapseTwo_nonneg S hQ _))

theorem height_nonneg {P : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) {m : ℕ} {B : Fin m → ℝ}
    (hB : ∀ i, 0 ≤ B i) : 0 ≤ height P Q m B := by
  refine add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (hB i)))) ?_
  exact mul_nonneg (Commuted.constant_nonneg m) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (hB _))

theorem height_mono {P P' : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : P ≤ P') (k : Q ≤ Q')
    {m : ℕ} {B B' : Fin m → ℝ} (hB : ∀ i, 0 ≤ B i) (h' : ∀ i, B i ≤ B' i) :
    height P Q m B ≤ height P' Q' m B' := by
  have hp := hP.trans h
  have hq := hQ.trans k
  have hb (i) := (hB i).trans (h' i)
  have hc := Commuted.constant_nonneg m
  unfold height
  gcongr <;> first | apply h' | apply hb | apply hB

theorem lapseTwo_mono (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hs : S ≤ S') (hq : Q ≤ Q') (j : ℕ) :
    lapseTwo S Q j ≤ lapseTwo S' Q' j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => rw [lapseTwo,lapseTwo]
    | 1 => rw [lapseTwo,lapseTwo]; exact hq
    | m+2 =>
      rw [lapseTwo,lapseTwo]
      have hp : point S Q ≤ point S' Q' := by
        have := hS.trans hs
        unfold point
        gcongr
      apply Real.sqrt_le_sqrt
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (height_mono (point_nonneg hS hQ) hQ hp hq
          (fun i => lapseTwo_nonneg S hQ (i.val+1)) (fun i => ih _ (by omega))) (by norm_num))
        (ih _ (by omega)) (lapseTwo_nonneg S hQ _) (mul_nonneg (by norm_num)
          (height_nonneg (point_nonneg (hS.trans hs) (hQ.trans hq)) (hQ.trans hq)
            (fun _ => lapseTwo_nonneg _ (hQ.trans hq) _)))

theorem lapseSup_mono (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hs : S ≤ S') (hq : Q ≤ Q') (j : ℕ) :
    lapseSup S Q j ≤ lapseSup S' Q' j := by
  unfold lapseSup
  exact add_le_add (mul_le_mul hs (lapseTwo_mono hS hQ hs hq _) (lapseTwo_nonneg _ hQ _)
      (hS.trans hs))
    (mul_le_mul (by gcongr) (lapseTwo_mono hS hQ hs hq _) (lapseTwo_nonneg _ hQ _)
      (by positivity))

end Curvature.ClassicalLapse
