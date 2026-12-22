import Curvature.Einstein.CanonicalRegions
import Curvature.Einstein.Cauchy
import Curvature.Einstein.Coordinates
import Curvature.Parabolic.GraphCoefficients.Bilinear
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Comparing the observer length with Euclidean length

Lemma 70.7 (`st:fd094-1:velocity`). Reflect the second argument
of the positive form across the observer. Cauchy–Schwarz then bounds
the original Lorentzian pairing by the two observer lengths. The time
reflection for the flat form gives the lower norm estimate.
-/

open Filter Metric Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.Velocity

open Einstein (X Sym eta entryNorm)
open RicciCoordinates (form)
open Parabolic.Graph (form_bound form_sub form_inner)

variable {G : Sym 4} {b M : ℝ} {V : X}

theorem form_error (hb : entryNorm (G - eta) ≤ b) (u v : X) :
    |form G.val u v - form eta.val u v| ≤ b * (‖u‖ * ‖v‖) := by
  rw [← form_sub]
  exact (form_bound _ _ _).trans (mul_le_mul_of_nonneg_right
    ((Einstein.op_le_entryNorm (G - eta)).trans hb) (by positivity))

def observerSq (G : Sym 4) (V u : X) :=
  form G.val u u + 2 * (form G.val V u)^2

def length (G : Sym 4) (V u : X) := Real.sqrt (observerSq G V u)

def upper (M : ℝ) := Real.sqrt (2 + 8*M^2)

def factor (M : ℝ) := 2 * upper M

theorem upper_pos (M : ℝ) : 0 < upper M := by unfold upper; positivity

theorem factor_pos (M : ℝ) : 0 < factor M := mul_pos two_pos (upper_pos M)

theorem flat_norm (u : X) : ‖euclideanOperator eta.val u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← gram_matrix_form,(Einstein.symm eta).eq,Einstein.eta_mul_self,Matrix.one_mulVec,
    ← Symmetric.inner_eq_dot u u,real_inner_self_eq_norm_sq]

theorem upper_bound (hb : entryNorm (G - eta) ≤ 1/2) (hm : ‖V‖ ≤ M) (u : X) :
    length G V u ≤ upper M * ‖u‖ := by
  have hg : ‖euclideanOperator G.val‖ ≤ 2 := by
    have hi : ‖G.val - eta.val‖ ≤ 1/2 := (Einstein.op_le_entryNorm (G-eta)).trans hb
    change ‖G.val‖ ≤ 2
    linarith [norm_le_norm_sub_add G.val eta.val,Einstein.eta_norm]
  have he (v w : X) := (form_bound G.val v w).trans
    (mul_le_mul_of_nonneg_right hg (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have ha := (he V u).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) (by norm_num))
  have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hs
  rw [length,upper,Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
  exact ⟨by positivity,by unfold observerSq; nlinarith only [hs,(le_abs_self _).trans (he u u)]⟩

theorem pairing (hV : form G.val V V = -1) (hq : ∀ u, 0 ≤ observerSq G V u) (u v : X) :
    |form G.val u v| ≤ length G V u * length G V v := by
  have hh (t : ℝ) : 0 ≤ observerSq G V u * (t*t) +
      (2 * form G.val u v) * t + observerSq G V v := by
    have he := hq (t • u + (v + (2 * form G.val V v) • V))
    have hsym := RicciCoordinates.form_symm (Einstein.symm G)
    simp only [observerSq,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hV,
      hsym u V,hsym v V,hsym v u] at he
    unfold observerSq
    exact he.trans_eq (by ring)
  have he := discrim_le_zero hh
  rw [discrim] at he
  unfold length
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (hq _),Real.sq_sqrt (hq _)]
  linarith

theorem comparison (hb : entryNorm (G - eta) ≤ 1/2) (hm : ‖V‖ ≤ M)
    (hV : form G.val V V = -1) (hq : ∀ u, 0 ≤ observerSq G V u) (u : X) :
    ‖u‖ ≤ factor M * length G V u ∧ length G V u ≤ factor M * ‖u‖ := by
  refine ⟨?_,(upper_bound hb hm u).trans (mul_le_mul_of_nonneg_right
    (by unfold factor; linarith [upper_pos M]) (norm_nonneg _))⟩
  have hp : 0 ≤ length G V u := Real.sqrt_nonneg _
  rcases (norm_nonneg u).eq_or_lt with he|he
  · rw [← he]
    exact mul_nonneg (factor_pos M).le hp
  let v := euclideanOperator eta.val u
  have hv : ‖v‖ = ‖u‖ := flat_norm u
  have hv' : form eta.val u v = ‖u‖^2 := by
    rw [form_inner,show v = _ from rfl,← euclideanOperator_mul,Einstein.eta_mul_self,
      euclideanOperator_one,real_inner_self_eq_norm_sq]
  have h := (abs_le.mp (form_error hb u v)).1
  rw [hv,hv'] at h
  have h' := (le_abs_self _).trans ((pairing hV hq u v).trans
    (mul_le_mul_of_nonneg_left (upper_bound hb hm v) hp))
  rw [hv] at h'
  apply le_of_mul_le_mul_right _ he
  unfold factor
  linarith

end Curvature.Exterior.Velocity
