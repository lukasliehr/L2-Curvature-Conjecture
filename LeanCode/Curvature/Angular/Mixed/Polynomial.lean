import Curvature.Angular.Mixed.Toolkit
import Curvature.Angular.Rotations.Kernel

/-!
# Separated polynomials in the two sphere variables

A polynomial kernel is a finite sum of separated terms. The inductive
description permits rotation and integration of one variable while keeping
the other as a polynomial, with no passage to limits.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Angular

/-- Finite sums of products `p(z) q(w)` of real coordinate polynomials. -/
inductive IsPairPoly : (Space → Space → ℝ) → Prop
  | term {p q} : IsPoly p → IsPoly q → IsPairPoly (fun z w => p z * q w)
  | add {f g} : IsPairPoly f → IsPairPoly g → IsPairPoly (fun z w => f z w + g z w)

def rotZ (i : Fin 3) (f : Space → Space → ℝ) (z w : Space) : ℝ :=
  R i (fun v => f v w) z

def rotW (i : Fin 3) (f : Space → Space → ℝ) (z w : Space) : ℝ :=
  R i (f z) w

def lapZ (f : Space → Space → ℝ) (z w : Space) : ℝ := A (fun v => f v w) z

namespace IsPairPoly

variable {f g : Space → Space → ℝ} {p q : Space → ℝ}

theorem const (a : ℝ) : IsPairPoly (fun _ _ => a) := by
  simpa only [one_mul] using term (.const 1) (.const a)

theorem mul (hf : IsPairPoly f) (hg : IsPairPoly g) :
    IsPairPoly (fun z w => f z w * g z w) := by
  induction hf with
  | @term a b ha hb =>
    induction hg with
    | @term c d hc hd =>
      simp only [mul_mul_mul_comm (a _) (b _) (c _) (d _)]
      exact term (ha.mul hc) (hb.mul hd)
    | add _ _ h k => simp only [mul_add]; exact h.add k
  | add _ _ h k => simp only [add_mul]; exact h.add k

theorem pow (hf : IsPairPoly f) (n : ℕ) : IsPairPoly (fun z w => f z w ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem div_const (hf : IsPairPoly f) (a : ℝ) :
    IsPairPoly (fun z w => f z w / a) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (.const _)

theorem sum {ι : Type*} (s : Finset ι) {k : ι → Space → Space → ℝ}
    (h : ∀ i ∈ s, IsPairPoly (k i)) : IsPairPoly (fun z w => ∑ i ∈ s, k i z w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem first (hf : IsPairPoly f) (w : Space) : IsPoly (fun z => f z w) := by
  induction hf with
  | term hp _ => exact hp.mul (.const _)
  | add _ _ h k => exact h.add k

theorem second (hf : IsPairPoly f) (z : Space) : IsPoly (f z) := by
  induction hf with
  | term _ hq => exact (IsPoly.const _).mul hq
  | add _ _ h k => exact h.add k

theorem continuous (hf : IsPairPoly f) :
    Continuous (fun p : Sphere × Sphere => f p.1 p.2) := by
  induction hf with
  | term hp hq =>
    exact (hp.continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
      (hq.continuous.comp (continuous_subtype_val.comp continuous_snd))
  | add _ _ h k => exact h.add k

theorem rotZ_term (hp : IsPoly p) (q : Space → ℝ) (i : Fin 3) :
    rotZ i (fun z w => p z * q w) = fun z w => R i p z * q w := by
  funext z w
  simp only [rotZ, R_mul hp (.const (q w)), R_const, mul_zero, add_zero]

theorem rotW_term (p : Space → ℝ) (hq : IsPoly q) (i : Fin 3) :
    rotW i (fun z w => p z * q w) = fun z w => p z * R i q w := by
  funext z w
  simp only [rotW, R_mul (.const (p z)) hq, R_const, zero_mul, zero_add]

theorem rotZ_add (hf : IsPairPoly f) (hg : IsPairPoly g) (i : Fin 3) :
    rotZ i (fun z w => f z w + g z w) = fun z w => rotZ i f z w + rotZ i g z w :=
  funext fun z => funext fun w => R_add (hf.first w) (hg.first w) i z

theorem rotW_add (hf : IsPairPoly f) (hg : IsPairPoly g) (i : Fin 3) :
    rotW i (fun z w => f z w + g z w) = fun z w => rotW i f z w + rotW i g z w :=
  funext fun z => funext fun w => R_add (hf.second z) (hg.second z) i w

theorem rot₁ (hf : IsPairPoly f) (i : Fin 3) : IsPairPoly (rotZ i f) := by
  induction hf with
  | term hp hq => rw [rotZ_term hp]; exact term (hp.rot i) hq
  | add hf hg h k => rw [rotZ_add hf hg]; exact h.add k

theorem rot₂ (hf : IsPairPoly f) (i : Fin 3) : IsPairPoly (rotW i f) := by
  induction hf with
  | term hp hq => rw [rotW_term _ hq]; exact term hp (hq.rot i)
  | add hf hg h k => rw [rotW_add hf hg]; exact h.add k

theorem lapZ_term (hp : IsPoly p) (q : Space → ℝ) :
    lapZ (fun z w => p z * q w) = fun z w => A p z * q w := by
  funext z w
  change -(∑ i, rotZ i (rotZ i (fun z w => p z * q w)) z w) = _
  simp only [rotZ_term hp, rotZ_term (hp.rot _), A, neg_mul, Finset.sum_mul]

theorem lapZ_add (hf : IsPairPoly f) (hg : IsPairPoly g) :
    lapZ (fun z w => f z w + g z w) = fun z w => lapZ f z w + lapZ g z w := by
  funext z w
  change -(∑ i, rotZ i (rotZ i (fun z w => f z w + g z w)) z w) =
    -(∑ i, rotZ i (rotZ i f) z w) + -(∑ i, rotZ i (rotZ i g) z w)
  simp only [rotZ_add hf hg, rotZ_add (hf.rot₁ _) (hg.rot₁ _), Finset.sum_add_distrib, neg_add]

theorem laplacian (hf : IsPairPoly f) : IsPairPoly (lapZ f) := by
  induction hf with
  | term hp hq => rw [lapZ_term hp]; exact term hp.laplacian hq
  | add hf hg h k => rw [lapZ_add hf hg]; exact h.add k

/-- The two variables can be rotated in either order. -/
theorem rotZ_rotW (hf : IsPairPoly f) (i j : Fin 3) :
    rotZ i (rotW j f) = rotW j (rotZ i f) := by
  induction hf with
  | term hp hq => rw [rotW_term _ hq, rotZ_term hp, rotZ_term hp, rotW_term _ hq]
  | add hf hg h k =>
    rw [rotW_add hf hg, rotZ_add (hf.rot₂ _) (hg.rot₂ _),
      rotZ_add hf hg, rotW_add (hf.rot₁ _) (hg.rot₁ _), h, k]

theorem lapZ_rotW (hf : IsPairPoly f) (j : Fin 3) :
    lapZ (rotW j f) = rotW j (lapZ f) := by
  induction hf with
  | term hp hq => rw [rotW_term _ hq, lapZ_term hp, lapZ_term hp, rotW_term _ hq]
  | add hf hg h k =>
    rw [rotW_add hf hg, lapZ_add (hf.rot₂ _) (hg.rot₂ _),
      lapZ_add hf hg, rotW_add hf.laplacian hg.laplacian, h, k]

end IsPairPoly

theorem isPairPoly_xSpace : IsPairPoly xSpace := by
  have h : IsPairPoly (fun z w => ⟪z, w⟫) := by
    simp only [PiLp.inner_apply, Real.inner_apply]
    exact IsPairPoly.sum _ (k := fun i z w => z i * w i) fun i _ => .term (.coord i) (.coord i)
  exact ((IsPairPoly.const 1).add h).div_const 2

def FSpace (N : ℕ) (z w : Space) : ℝ := F N (xSpace z w)

theorem isPairPoly_FSpace (N : ℕ) : IsPairPoly (FSpace N) :=
  IsPairPoly.sum (Finset.range N) (k := fun j z w => xSpace z w ^ (j + 1) / ((j : ℝ) + 1))
    fun _ _ => (isPairPoly_xSpace.pow _).div_const _

theorem isPairPoly_JSpace (N : ℕ) : IsPairPoly (JSpace N) :=
  (IsPairPoly.const _).mul (isPairPoly_xSpace.pow _)

end Curvature.Angular
