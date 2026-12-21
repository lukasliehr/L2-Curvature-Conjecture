import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Complex.Order

/-!
# Closed nonnegative forms

Definition 22.9 (`st:heat-a:closed-form`). The form domain carries its own
Hilbert norm. We store the contractive inclusion and recover the uniquely
determined form by subtracting the ambient inner product. The first
argument of `q` is linear, so mathlib's two inner product slots are reversed.
-/

open scoped ComplexConjugate ComplexOrder InnerProductSpace

noncomputable section

namespace Curvature.Heat

/-- A dense, injective, contractive inclusion of the form Hilbert space. -/
structure ClosedForm (H V : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] where
  iota : V →L[ℂ] H
  injective : Function.Injective iota
  dense : DenseRange iota
  norm_le : ∀ v, ‖iota v‖ ≤ ‖v‖

namespace ClosedForm

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (F : ClosedForm H V)

def q (u v : V) : ℂ := ⟪v,u⟫_ℂ - ⟪F.iota v,F.iota u⟫_ℂ

theorem inner_eq_add (u v : V) :
    ⟪v,u⟫_ℂ = ⟪F.iota v,F.iota u⟫_ℂ + F.q u v :=
  (add_sub_cancel _ _).symm

theorem q_add_left (u w v : V) : F.q (u + w) v = F.q u v + F.q w v := by
  simp only [q, map_add, inner_add_right, add_sub_add_comm]

theorem q_smul_left (a : ℂ) (u v : V) : F.q (a • u) v = a * F.q u v := by
  simp only [q, map_smul, inner_smul_right, mul_sub]

theorem q_add_right (u v w : V) : F.q u (v + w) = F.q u v + F.q u w := by
  simp only [q, map_add, inner_add_left, add_sub_add_comm]

theorem q_smul_right (a : ℂ) (u v : V) : F.q u (a • v) = conj a * F.q u v := by
  simp only [q, map_smul, inner_smul_left, mul_sub]

theorem q_conj (u v : V) : conj (F.q u v) = F.q v u := by
  rw [q, q, map_sub, inner_conj_symm, inner_conj_symm]

theorem continuous_q : Continuous (Function.uncurry F.q) := by
  unfold Function.uncurry q
  fun_prop

theorem q_self (u : V) : F.q u u = ↑(‖u‖ ^ 2 - ‖F.iota u‖ ^ 2 : ℝ) := by
  simp [q]

theorem q_nonneg (u : V) : 0 ≤ F.q u u := by
  rw [F.q_self, Complex.zero_le_real, sub_nonneg]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (F.norm_le u)

theorem norm_sq (u : V) : ‖u‖ ^ 2 = ‖F.iota u‖ ^ 2 + (F.q u u).re := by
  rw [F.q_self, Complex.ofReal_re, add_sub_cancel]

theorem norm_eq (u : V) : ‖u‖ = Real.sqrt (‖F.iota u‖ ^ 2 + (F.q u u).re) := by
  rw [← F.norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem norm_iota_le : ‖F.iota‖ ≤ 1 :=
  F.iota.opNorm_le_bound zero_le_one fun v => by simpa using F.norm_le v

/-- Any nonnegative energy inducing the given Hilbert norm yields this
representation. The inner product identity forces all its form laws. -/
def ofEnergy (i : V →L[ℂ] H) (e : V → V → ℂ) (hi : Function.Injective i) (hd : DenseRange i)
    (he : ∀ u, 0 ≤ e u u) (h : ∀ u v, ⟪v,u⟫_ℂ = ⟪i v,i u⟫_ℂ + e u v) :
    ClosedForm H V where
  iota := i
  injective := hi
  dense := hd
  norm_le u := by
    have hu : ⟪i u,i u⟫_ℂ ≤ ⟪u,u⟫_ℂ := (le_add_of_nonneg_right (he u)).trans_eq (h u u).symm
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa [← Complex.ofReal_pow] using hu

theorem ofEnergy_q (i : V →L[ℂ] H) (e : V → V → ℂ) (hi : Function.Injective i)
    (hd : DenseRange i) (he : ∀ u, 0 ≤ e u u)
    (h : ∀ u v, ⟪v,u⟫_ℂ = ⟪i v,i u⟫_ℂ + e u v) : (ofEnergy i e hi hd he h).q = e := by
  funext u v
  exact sub_eq_iff_eq_add'.mpr (h u v)

section Gradient

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (i : V →L[ℂ] H) (D : V →L[ℂ] G) (hi : Function.Injective i) (hd : DenseRange i)
    (h : ∀ u v, ⟪v,u⟫_ℂ = ⟪i v,i u⟫_ℂ + ⟪D v,D u⟫_ℂ)

/-- The energy of a gradient in a second Hilbert space. -/
def ofGradient : ClosedForm H V :=
  ofEnergy i (fun u v => ⟪D v,D u⟫_ℂ) hi hd
    (fun u => by simp [← Complex.ofReal_pow]) h

theorem ofGradient_q (u v : V) :
    (ofGradient i D hi hd h).q u v = ⟪D v,D u⟫_ℂ :=
  sub_eq_iff_eq_add'.mpr (h u v)

end Gradient
end ClosedForm
end Curvature.Heat
