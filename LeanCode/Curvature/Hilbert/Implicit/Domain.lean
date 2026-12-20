import Curvature.Hilbert.Inverse
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The sum norm and partial inverses on a fixed ball

Theorem 6.16 (`st:hilbert-a:implicit-ball`). All quantitative bounds refer
to the sum norm. In particular neither coordinate inclusion loses a constant.
-/

open Metric Set
open scoped ContDiff

noncomputable section

namespace Curvature.Hilbert.ImplicitBall

abbrev Domain (X Y : Type*) := WithLp 1 (X × Y)

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def pair (x : X) (y : Y) : Domain X Y := WithLp.toLp 1 (x, y)

def horizontal (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : X →L[ℝ] Domain X Y :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ X Y).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ X Y)

def vertical (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Y →L[ℝ] Domain X Y :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ X Y).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ X Y)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
@[simp] theorem pair_norm (x : X) (y : Y) : ‖pair x y‖ = ‖x‖ + ‖y‖ :=
  WithLp.prod_norm_eq_of_L1 _

theorem pair_eq (x : X) (y : Y) : pair x y = horizontal X Y x + vertical X Y y := by
  change pair x y = pair x (0 : Y) + pair (0 : X) y
  simp [pair, ← WithLp.toLp_add]

theorem horizontal_le : ‖horizontal X Y‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖pair x (0 : Y)‖ ≤ _
  simp

theorem vertical_le : ‖vertical X Y‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  change ‖pair (0 : X) y‖ ≤ _
  simp

theorem horizontal_derivative (x : X) (y : Y) :
    HasFDerivAt (fun t => pair t y) (horizontal X Y) x := by
  simp_rw [pair_eq]
  exact (horizontal X Y).hasFDerivAt.add_const _

theorem vertical_derivative (x : X) (y : Y) :
    HasFDerivAt (pair x) (vertical X Y) y := by
  change HasFDerivAt (fun t => pair x t) _ _
  simp_rw [pair_eq]
  exact (vertical X Y).hasFDerivAt.const_add _

def Dx (F : Domain X Y → Z) (x : X) (y : Y) : X →L[ℝ] Z :=
  (fderiv ℝ F (pair x y)).comp (horizontal X Y)

def Dy (F : Domain X Y → Z) (x : X) (y : Y) : Y →L[ℝ] Z :=
  (fderiv ℝ F (pair x y)).comp (vertical X Y)

def K (L : Y ≃L[ℝ] Z) (q : ℝ) : ℝ := ‖L.symm.toContinuousLinearMap‖ / (1 - q)

/-- The hypotheses on the parameter set and on the closed ball. Allow any
open convex parameter set, including open balls of arbitrary radius. -/
structure Bounds (F : Domain X Y → Z) (L : Y ≃L[ℝ] Z)
    (P : Set X) (c : Y) (R q : ℝ) (k : ℕ∞ω) (M : ℕ → ℝ) : Prop where
  openP : IsOpen P
  convexP : Convex ℝ P
  positive : 0 < R
  nonneg : 0 ≤ q
  small : q < 1
  order : 1 ≤ k
  smooth : ∀ x ∈ P, ∀ y ∈ closedBall c R, ContDiffAt ℝ k F (pair x y)
  bound : ∀ j : ℕ, 1 ≤ j → (j : ℕ∞ω) ≤ k → ∀ x ∈ P, ∀ y ∈ closedBall c R,
    ‖iteratedFDeriv ℝ j F (pair x y)‖ ≤ M j
  near : ∀ x ∈ P, ∀ y ∈ closedBall c R,
    ‖ContinuousLinearMap.id ℝ Y - L.symm.toContinuousLinearMap.comp (Dy F x y)‖ ≤ q
  centre : ∀ x ∈ P, ‖L.symm (F (pair x c))‖ ≤ (1 - q) * R

namespace Bounds

variable {F : Domain X Y → Z} {L : Y ≃L[ℝ] Z} {P : Set X} {c : Y} {R q : ℝ}
    {k : ℕ∞ω} {M : ℕ → ℝ} (h : Bounds F L P c R q k M)
    {x : X} {y : Y}

include h

theorem K_nonneg : 0 ≤ K L q := div_nonneg (norm_nonneg _) (sub_nonneg.mpr h.small.le)

theorem order_ne : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one h.order)

theorem dx_le (hx : x ∈ P) (hy : y ∈ closedBall c R) : ‖Dx F x y‖ ≤ M 1 := by
  have hm := h.bound 1 le_rfl (by simpa using h.order) x hx y hy
  rw [norm_iteratedFDeriv_one] at hm
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) horizontal_le).trans hm)

theorem partial_inverse [CompleteSpace Y] (hx : x ∈ P) (hy : y ∈ closedBall c R) :
    (Dy F x y).IsInvertible ∧ ‖(Dy F x y).inverse‖ ≤ K L q := by
  have he : L.symm.toContinuousLinearMap.comp (Dy F x y - L.toContinuousLinearMap) =
      -(ContinuousLinearMap.id ℝ Y - L.symm.toContinuousLinearMap.comp (Dy F x y)) := by
    ext z
    simp
  have hn : ‖L.symm.toContinuousLinearMap.comp (Dy F x y - L.toContinuousLinearMap)‖ ≤ q := by
    rw [he, norm_neg]
    exact h.near x hx y hy
  obtain ⟨e, heq, hb⟩ := local_inverse L (Dy F x y) (hn.trans_lt h.small)
  refine ⟨⟨e, heq⟩, ?_⟩
  have hi : (Dy F x y).inverse = e.symm.toContinuousLinearMap := by
    rw [← heq]
    apply ContinuousLinearMap.inverse_eq <;> ext z <;> simp
  rw [hi]
  exact hb.trans (div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr h.small)
    (sub_le_sub_left hn _))

end Bounds

end Curvature.Hilbert.ImplicitBall
