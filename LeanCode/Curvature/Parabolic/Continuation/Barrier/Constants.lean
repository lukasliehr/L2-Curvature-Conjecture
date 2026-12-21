import Curvature.Parabolic.Continuation.Barrier.Calculus

/-!
# Uniform coefficients for polynomial barriers

Lemma `st:zero-strip:barrier`. The two powers have a common relative
bound for all coordinate derivatives of orders one and two. It is
chosen before the strip, the amplitude and the perturbation.
-/

open Filter Metric Set
open scoped Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation.Barrier
open Sobolev (axis)
open Graph (Plane)
open Weight (power power_pos)

structure Relative (D : ℝ) (u : Plane → ℝ) : Prop where
  first : ∀ i y, |partialAt i u y| ≤ D * u y
  second : ∀ i j y, |partialAt i (partialAt j u) y| ≤ D * u y

private theorem finite_bound {ι : Type*} [Finite ι] {q : ℝ} (f : ι → Plane → ℝ)
    (h : ∀ i, ∃ d : ℝ, 0 ≤ d ∧ ∀ y, |f i y| ≤ d * power q y) :
    ∃ D : ℝ, ∀ i y, |f i y| ≤ D * power q y := by
  choose d _ hd using h
  obtain ⟨D,hD⟩ := Finite.bddAbove_range d
  exact ⟨D,fun i y => (hd i y).trans
    (mul_le_mul_of_nonneg_right (hD (mem_range_self i)) (power_pos _ _).le)⟩

private theorem term_bound {q r : ℝ} {f : Plane → ℝ}
    (h : Weight.Term r f) (hr : r ≤ q) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ y, |f y| ≤ d * power q y := by
  obtain ⟨d,hd,hf⟩ := h.bound
  exact ⟨d,hd,fun y => (hf y).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Weight.one_le y) hr) hd)⟩

private theorem relative (q : ℝ) : ∃ D : ℝ, 1 ≤ D ∧ Relative D (power q) := by
  obtain ⟨A,hA⟩ := finite_bound (q := q) (fun i => partialAt i (power q))
    fun i => term_bound ((Weight.Term.radial q).diff (axis i)) (by linarith)
  obtain ⟨B,hB⟩ := finite_bound (q := q) (fun i : Fin 2 × Fin 2 =>
    partialAt i.1 (partialAt i.2 (power q))) fun i =>
      term_bound (((Weight.Term.radial q).diff (axis i.2)).diff (axis i.1)) (by linarith)
  exact ⟨max 1 (max A B),le_max_left _ _,
    fun i y => (hA i y).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (power_pos _ _).le),
    fun i j y => (hB (i,j) y).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (power_pos _ _).le)⟩

def D (N : ℝ) := max (relative (-N)).choose (relative 2).choose

theorem D_one (N : ℝ) : 1 ≤ D N :=
  (relative (-N)).choose_spec.1.trans (le_max_left _ _)

def C (K N : ℝ) := K * (2 + 6 * D N)

theorem C_pos {K : ℝ} (hK : 1 ≤ K) (N : ℝ) : 0 < C K N :=
  mul_pos (zero_lt_one.trans_le hK) (by linarith [D_one N])

def Z (N M δ : ℝ) (y : Plane) := M * power (-N) y + δ * power 2 y

theorem Z_smooth (N M δ : ℝ) : ContDiff ℝ 2 (Z N M δ) := by
  have hh (q : ℝ) : ContDiff ℝ 2 (power q) := (Weight.smooth q).of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  exact (contDiff_const.mul (hh (-N))).add (contDiff_const.mul (hh 2))

theorem Z_pos {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (N : ℝ) (y : Plane) :
    0 < Z N M δ y :=
  add_pos_of_nonneg_of_pos (mul_nonneg hM (power_pos _ _).le) (mul_pos hδ (power_pos _ _))

private theorem combo {D₁ D₂ a b u v M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : |a| ≤ D₁ * u) (hb : |b| ≤ D₂ * v) :
    |M * a + δ * b| ≤ max D₁ D₂ * (M * u + δ * v) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hM,abs_of_nonneg hδ,mul_add,
    mul_left_comm (max D₁ D₂) M,mul_left_comm (max D₁ D₂) δ]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu)) hM)
    (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hv)) hδ)

theorem Z_relative {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (N : ℝ) :
    Relative (D N) (Z N M δ) := by
  have hu : ContDiff ℝ 2 (power (-N)) := (Weight.smooth _).of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hv : ContDiff ℝ 2 (power 2) := (Weight.smooth _).of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hu' := hu.differentiable (by simp)
  have hv' := hv.differentiable (by simp)
  have ha := (relative (-N)).choose_spec.2
  have hb := (relative 2).choose_spec.2
  constructor
  · intro i y
    unfold Z
    rw [partial_add (hu'.const_mul M) (hv'.const_mul δ),partial_scale hu',partial_scale hv']
    exact combo hM hδ.le (power_pos _ _).le (power_pos _ _).le (ha.first i y) (hb.first i y)
  · intro i j y
    unfold Z
    rw [double_combination hu hv]
    exact combo hM hδ.le (power_pos _ _).le (power_pos _ _).le (ha.second i j y) (hb.second i j y)

end Curvature.Parabolic.Continuation.Barrier
