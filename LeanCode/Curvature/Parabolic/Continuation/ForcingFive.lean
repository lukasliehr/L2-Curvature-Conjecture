import Curvature.Parabolic.Continuation.ForcingFive.Top
import Curvature.Parabolic.Continuation.ForcingFive.Expansion
import Curvature.Parabolic.Continuation.Sobolev.Integer

/-!
# The differentiated graph forcing at order five

Lemma 21.9 (`st:strip:forcing-five`). One data-dependent constant
is used for every ordered derivative, at every height and time.
The small leading term uses precisely the numerical constant
from the slope threshold.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive

open Graph (Plane Field size deviation)
open Graph.Coefficient (cost cost_nonneg)
open Sobolev (directional classicalGradient axis Hs)
open Expansion (Term Good)
open Threshold (Gstar Gstar_one Hstar Hstar_three Nstar Lstar)

theorem forcing_eq (g k : Field) (s : ℝ) (r : Plane → ℝ) :
    F g k s r = Expansion.forcing (fields g k) s r := by
  funext x
  simp only [Expansion.forcing,fields,Function.comp_apply,packed_coefficients]
  rfl

variable {R lo hi e M D : ℝ} {g k : Field} {t : Term} {n : ℕ}
    {r : Plane → ℝ} {u : H 9}
    (h : Data R lo hi g k) (hg : deviation g ≤ e) (he : 0 ≤ e) (he' : e ≤ 1/10)
    (hd : R ≤ D) (hm : size 6 g k ≤ M)
    (hr : ContDiff ℝ ∞ r) (hu : ∀ x, Hs.realRepresentative u x = r x)
    (hp : ∀ x, ‖classicalGradient r x‖ ≤ e)

private theorem leading_nonneg (he : 0 ≤ e) (u : H 9) :
    0 ≤ Hstar * Gstar^6 * e * seventh u :=
  mul_nonneg (mul_nonneg (mul_nonneg ((by norm_num : (0:ℝ) ≤ 3).trans Hstar_three)
    (pow_nonneg (zero_le_one.trans Gstar_one) _)) he) (seventh_nonneg _)

private theorem data_nonneg (D : ℝ) (hm : 0 ≤ M) :
    0 ≤ perTerm D M :=
  add_nonneg (add_nonneg zero_le_one lpNorm_nonneg)
    (mul_nonneg (cost_nonneg _ zero_le_one hm) (pow_nonneg (zero_le_one.trans Gstar_one) _))

include h hg he he' hd hm hr hu hp

theorem term (s : ℝ) (hn : n ≤ 5) (ht : Good n t) :
    Estimate (t.value (fields g k) s r)
      (Hstar * Gstar^6 * e * seventh u + perTerm D M * (1 + sixth u)) := by
  have hc := cost_nonneg 5 zero_le_one ((Graph.size_nonneg _ _ _).trans hm)
  have hD : 0 ≤ diskCost D M := lpNorm_nonneg
  have hG := pow_nonneg (zero_le_one.trans Gstar_one) 6
  have h₆ := sixth_nonneg u
  have htop := leading_nonneg he u
  have hlow := data_nonneg D ((Graph.size_nonneg _ _ _).trans hm)
  by_cases hw : t.weight = 6
  · exact (top_term h hg he he' hr hu hp s hn ht hw).mono
      (le_add_of_nonneg_right (mul_nonneg hlow (add_nonneg zero_le_one h₆)))
  have hl := ht.weight
  by_cases hz : t.weight = 0
  · refine (zero_term h hg he' hm hr hu hp hd s hn ht hz).mono
      (le_trans ?_ (le_add_of_nonneg_left htop))
    calc
      _ ≤ (1 + diskCost D M) * (1 + sixth u) := by
        nlinarith only [mul_nonneg hD h₆]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hc hG)) (add_nonneg zero_le_one h₆)
  · refine (low_term h hg he he' hm hr hu hp s hn ht (by omega) (by omega)).mono
      (le_trans ?_ (le_add_of_nonneg_left htop))
    rw [← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_left (add_nonneg zero_le_one hD))
      (le_add_of_nonneg_left zero_le_one) h₆ hlow

theorem estimate (s : ℝ) (l : List (Fin 2)) (hl : l.length ≤ 5) :
    MemLp (directional (l.map axis) (F g k s r)) 2 volume ∧
    (eLpNorm (directional (l.map axis) (F g k s r)) 2 volume).toReal ≤
      Lstar * e * seventh u + constant D M * (1 + sixth u) := by
  have hb := Estimate.list_sum (Expansion.terms l)
    (fun t => t.value (fields g k) s r)
    (fun _ ht => term h hg he he' hd hm hr hu hp s hl (Expansion.good ht))
  rw [forcing_eq,funext (Expansion.expansion (fields_smooth h) s hr l)]
  refine ⟨hb.1,?_⟩
  rw [toReal_eLpNorm hb.1.1]
  have h₆ := sixth_nonneg u
  have hn : 0 ≤ Hstar * Gstar^6 * e * seventh u + perTerm D M * (1 + sixth u) :=
    add_nonneg (leading_nonneg he u) (mul_nonneg (data_nonneg D
      ((Graph.size_nonneg _ _ _).trans hm)) (add_nonneg zero_le_one h₆))
  refine hb.2.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Expansion.count hl)) hn).trans ?_)
  rw [mul_add,← mul_assoc _ (perTerm D M)]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg zero_le_one h₆))
  unfold Lstar
  ring

omit hu in
/-- A smooth representative given only almost everywhere agrees with
the continuous Fourier representative at every point. -/
theorem estimate_of_represents (hrep : Represents 9 r u) (s : ℝ)
    (l : List (Fin 2)) (hl : l.length ≤ 5) :
    MemLp (directional (l.map axis) (F g k s r)) 2 volume ∧
    (eLpNorm (directional (l.map axis) (F g k s r)) 2 volume).toReal ≤
      Lstar * e * seventh u + constant D M * (1 + sixth u) := by
  have heq : r = Hs.realRepresentative u := Hs.realRepresentative_unique (by norm_num)
    u (hs₀ := by norm_num) hr.continuous (EventuallyEq.symm hrep)
  exact estimate h hg he he' hd hm hr (fun x => congrFun heq.symm x) hp s l hl

end Curvature.Parabolic.Continuation.ForcingFive
