import Curvature.Parabolic.Composition.Compact.Costs
import Curvature.Parabolic.Composition.Compact.Identity

/-!
# Products in the chain rule

A coefficient is the sum of its compact substitution and the fixed
constant. The first-order bound uses its pointwise size. At higher
orders the differentiated jet factor is always available at order
three, so the coarse two-factor estimate loses no derivatives.
-/

open Set Filter MeasureTheory
open scoped ENNReal Real InnerProductSpace SchwartzMap LineDeriv
noncomputable section

namespace Curvature.Parabolic.Composition.Compact

open Sobolev (Domain axis)
open Sobolev.Product (size size_nonneg size_mono size_zero size_succ_sq jet dot c c_nonneg)
open Metric
open scoped ContDiff

variable {G : X × Z → ℝ} {y₀ y₁ : X} {r ρ A R : ℝ} {k : ℕ} {q p : 𝓢(X,Z)}

def coeff (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (he₁ : r < ‖y₁-y₀‖) (hq : HasCompactSupport q) (i : Slot) : 𝓢(X,ℝ) :=
  apply (der i G) q (der_smooth hG _) (he.deriv hG he₁ _) hq

def slot (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (he₁ : r < ‖y₁-y₀‖) (hq : HasCompactSupport q) (i : Fin 2) (a : Fin 3) : 𝓢(X,ℝ) :=
  term (coeff hG he he₁ hq (.inr a)) (der (.inr a) G (y₁,0)) (dq i a q)

theorem slot_zero (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (he₁ : r < ‖y₁-y₀‖) (hA : 0 ≤ A) (h : Bound G (k+1) ρ A)
    (hq : HasCompactSupport q) (hqρ : ∀ y, ‖q y‖ ≤ ρ) (hqR : size 4 q ≤ R)
    (i : Fin 2) (a : Fin 3) : size 0 (slot hG he he₁ hq i a) ≤ A * R := by
  refine (size_pointwise _ (dq i a q) hA (fun y => ?_)).trans
    (mul_le_mul_of_nonneg_left ((size_mono (Nat.zero_le _) _).trans
      ((size_dq i a q).trans hqR)) hA)
  rw [slot,term_eq,coeff,apply_eq,sub_add_cancel,norm_mul]
  exact mul_le_mul_of_nonneg_right ((h.deriv _).value y _ (hqρ y)) (norm_nonneg _)

theorem term_bound (hk : k ≤ 3) {u v : 𝓢(X,ℝ)} {b M D : ℝ} (hb : ‖b‖ ≤ M)
    (hu : size k u ≤ M) (hv : size 3 v ≤ D) :
    size k (term u b v) ≤ 2 * B * M * D := by
  have hm := (norm_nonneg _).trans hb
  have hd := (size_nonneg _ _).trans hv
  have hB := zero_le_one.trans one_le_B
  refine (size_add _ _ _).trans ?_
  rw [size_smul]
  have h₁ : size k (dot u v) ≤ B * M * D :=
    (size_dot hk u v).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hB) hv
      (size_nonneg _ _) (by positivity))
  have h₂ : ‖b‖ * size k v ≤ B * M * D :=
    mul_le_mul (hb.trans (le_mul_of_one_le_left hm one_le_B))
      ((size_mono hk v).trans hv) (size_nonneg _ _) (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem slot_bound (hk : k ≤ 3) (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (hr : 0 < r) (he₁ : r < ‖y₁-y₀‖) (hρ : 0 < ρ) (hA : 0 ≤ A) (hR : 0 < R)
    (h : Bound G (k+1) ρ A)
    (hq : HasCompactSupport q) (hqρ : ∀ y, ‖q y‖ ≤ ρ) (hqR : size 4 q ≤ R)
    (i : Fin 2) (a : Fin 3)
    (hu : 1 ≤ k → size k (coeff hG he he₁ hq (.inr a)) ≤ budget k A r R) :
    size k (slot hG he he₁ hq i a) ≤ 3 * B * (budget k A r R * (1+R)) := by
  have hh := le_budget k hA hr hR
  have hm := hA.trans hh
  have hB := zero_le_one.trans one_le_B
  have hd := radius hm R
  by_cases hk' : 1 ≤ k
  · have hb := ((h.deriv (.inr a)).value y₁ 0 (by simpa using hρ.le)).trans hh
    refine (term_bound hk hb (hu hk') ((size_dq i a q).trans hqR)).trans ?_
    rw [mul_assoc (2*B)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hB) hd
      (by positivity) (by positivity)
  have he' := slot_zero hG he he₁ hA h hq hqρ hqR i a
  refine (show size k (slot hG he he₁ hq i a) ≤ A * R by rwa [show k = 0 by omega]).trans ?_
  exact ((mul_le_mul_of_nonneg_right hh hR.le).trans hd).trans
    (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (by norm_num) one_le_B))

theorem slot_difference (hk : k ≤ 3) (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (hr : 0 < r) (he₁ : r < ‖y₁-y₀‖) (hρ : 0 < ρ) (hA : 0 ≤ A) (hR : 0 < R)
    (h : Bound G (k+1) ρ A) (hq : HasCompactSupport q) (hqR : size 4 q ≤ R)
    (hp : HasCompactSupport p) (i : Fin 2) (a : Fin 3)
    (hd : size k (coeff hG he he₁ hq (.inr a) - coeff hG he he₁ hp (.inr a)) ≤
      budget k A r R * size 4 (q-p))
    (hu : size k (coeff hG he he₁ hp (.inr a)) ≤ budget k A r R * (1+R)) :
    size k (slot hG he he₁ hq i a - slot hG he he₁ hp i a) ≤
      3 * B * (budget k A r R * (1+R) * size 4 (q-p)) := by
  have hh := le_budget k hA hr hR
  have hm := hA.trans hh
  have hB := zero_le_one.trans one_le_B
  have hn := size_nonneg 4 (q-p)
  have hb := ((h.deriv (.inr a)).value y₁ 0 (by simpa using hρ.le)).trans
    (hh.trans (enlarge hm hR))
  rw [slot,slot,term_sub,← dq_sub]
  refine (size_add _ _ _).trans ((add_le_add
    ((size_dot hk _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hd hB)
      ((size_dq i a q).trans hqR) (size_nonneg _ _) (by positivity)))
    (term_bound hk hb hu (size_dq i a (q-p)))).trans ?_)
  have hz : 0 ≤ B * budget k A r R * size 4 (q-p) := by positivity
  linarith

end Curvature.Parabolic.Composition.Compact
