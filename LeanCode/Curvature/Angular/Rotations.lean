import Curvature.Angular.Rotations.Polynomial

/-!
# Integration by parts for rotations on the sphere

Lemma 80.61 (`st:angular:rotations`). A rotated polynomial is a finite
sum of products of a differentiable scalar function of the angle with
a polynomial in the coordinates. Consequently differentiation of its
integral only uses finite linearity. Invariance makes this integral
constant, yielding the desired skew-adjointness and energy identity.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Angular

variable {p q : Space → ℝ}

theorem R_V (i j k : Fin 3) (z : Space) :
    R i (fun w => V j w k) z = V j (V i z) k := by
  apply HasDerivAt.deriv
  simp only [V_add, V_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simpa only [one_mul, zero_add] using! ((hasDerivAt_const (0 : ℝ) (V j z k)).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (V j (V i z) k)))

/-- Finite sums with all dependence on the angle in scalar coefficients. -/
private inductive Separated : (ℝ → Space → ℝ) → Prop
  | term {a : ℝ → ℝ} {d : ℝ} {b : Space → ℝ} :
    HasDerivAt a d 0 → IsPoly b → Separated (fun t z => a t * b z)
  | add {f g} : Separated f → Separated g → Separated (fun t z => f t z + g t z)

namespace Separated

variable {f g : ℝ → Space → ℝ}

private theorem mul (hf : Separated f) (hg : Separated g) :
    Separated (fun t z => f t z * g t z) := by
  induction hf with
  | @term a _ b ha hb =>
    induction hg with
    | @term c _ d hc hd =>
      simp only [mul_mul_mul_comm (a _) (b _) (c _) (d _)]
      exact .term (ha.mul hc) (hb.mul hd)
    | add _ _ h k =>
      simp only [mul_add]
      exact h.add k
  | add _ _ h k =>
    simp only [add_mul]
    exact h.add k

private theorem poly (hf : Separated f) (t : ℝ) : IsPoly (f t) := by
  induction hf with
  | term _ h => exact (IsPoly.const _).mul h
  | add _ _ h k => exact h.add k

private theorem deriv_integral (hf : Separated f) :
    ∃ d : Space → ℝ, IsPoly d ∧ (∀ z, HasDerivAt (fun t => f t z) (d z) 0) ∧
      HasDerivAt (fun t => ∫ z : Sphere, f t z ∂σ) (∫ z : Sphere, d z ∂σ) 0 := by
  induction hf with
  | @term a d b ha hb =>
    refine ⟨fun z => d * b z, (IsPoly.const d).mul hb, fun z => ha.mul_const (b z), ?_⟩
    simp only [integral_const_mul]
    exact ha.mul_const _
  | @add f g hf hg h k =>
    obtain ⟨D, hD, hD', hi⟩ := h
    obtain ⟨E, hE, hE', hk⟩ := k
    refine ⟨fun z => D z + E z, hD.add hE, fun z => (hD' z).add (hE' z), ?_⟩
    simp only [integral_add hD.integrable hE.integrable,
      integral_add (hf.poly _).integrable (hg.poly _).integrable]
    exact hi.add hk

end Separated

private theorem rotated_polynomial (hp : IsPoly p) (i : Fin 3) :
    Separated (fun t z => p (rotation i t z)) := by
  induction hp with
  | const a =>
    simpa only [one_mul] using Separated.term
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)) (IsPoly.const a)
  | coord j =>
    have hvv : IsPoly (fun z => V i (V i z) j) :=
      ((isPoly_V i j).rot i).congr (R_V i i j)
    simp only [rotation_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine .add (.add ?_ (.term (Real.hasDerivAt_sin 0) (isPoly_V i j)))
      (.term ((Real.hasDerivAt_cos 0).const_sub 1) hvv)
    simpa only [one_mul] using Separated.term
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)) (IsPoly.coord j)
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

/-- An infinitesimal rotation has vanishing integral. -/
theorem integral_R (hp : IsPoly p) (i : Fin 3) :
    (∫ z : Sphere, R i p z ∂σ) = 0 := by
  obtain ⟨d, _, hd, hi⟩ := (rotated_polynomial hp i).deriv_integral
  have he : d = R i p := funext fun z => (hd z).unique (hp.rotation_deriv i z)
  have hc : (fun t => ∫ z : Sphere, p (rotation i t z) ∂σ) =
      fun _ : ℝ => ∫ z : Sphere, p z ∂σ := by
    funext t
    have hm := measurePreserving_rotate (rotation i t)
    have h := integral_map (μ := σ) hm.measurable.aemeasurable
      (f := fun z : Sphere => p z)
      (hp.continuous.comp continuous_subtype_val).aestronglyMeasurable
    rw [hm.map_eq] at h
    exact h.symm
  rw [hc, he] at hi
  exact hi.unique (hasDerivAt_const _ _)

/-- **Lemma 80.61** (`st:angular:rotations`), skew-adjointness on real polynomial restrictions. -/
theorem integral_R_mul (hp : IsPoly p) (hq : IsPoly q) (i : Fin 3) :
    (∫ z : Sphere, R i p z * q z ∂σ) = -(∫ z : Sphere, p z * R i q z ∂σ) := by
  have h := integral_R (hp.mul hq) i
  simp only [R_mul hp hq, integral_add ((hp.rot i).mul hq).integrable
    (hp.mul (hq.rot i)).integrable] at h
  exact eq_neg_of_add_eq_zero_left h

theorem integral_A (hp : IsPoly p) : (∫ z : Sphere, A p z ∂σ) = 0 := by
  unfold A
  rw [integral_neg, integral_finsetSum _ fun i _ => ((hp.rot i).rot i).integrable]
  simp [integral_R (hp.rot _)]

/-- **Lemma 80.61** (`st:angular:rotations`), energy identity, with the
squared real `L²` norms written as integrals of squares. -/
theorem energy (hp : IsPoly p) :
    (∫ z : Sphere, A p z * p z ∂σ) = ∑ i, ∫ z : Sphere, R i p z ^ 2 ∂σ := by
  simp only [A, neg_mul, Finset.sum_mul, integral_neg,
    integral_finsetSum _ fun i _ => (((hp.rot i).rot i).mul hp).integrable]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [integral_R_mul (hp.rot i) hp, neg_neg, sq]

end Curvature.Angular
