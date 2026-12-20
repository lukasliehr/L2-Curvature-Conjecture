import Curvature.Angular.Mixed.Polynomial
import Curvature.Angular.Rotations.Moments

/-!
# Rotation of a polynomial integral

Separate the two factors before integrating. The resulting polynomial can
be differentiated termwise even when the scalar input is merely in $L^2$.
-/

open MeasureTheory

noncomputable section

namespace Curvature.Angular

def polyAction (f : Space → Space → ℝ) (b : Sphere → ℝ) (z : Space) : ℝ :=
  ∫ w : Sphere, b w * f z w ∂σ

namespace IsPairPoly

variable {f g : Space → Space → ℝ} {a b : Sphere → ℝ}

theorem integrable (hf : IsPairPoly f) (hb : MemLp b 2 σ) (z : Space) :
    Integrable (fun w : Sphere => b w * f z w) σ :=
  hb.integrable_mul (hf.second z).memLp

theorem action_term (p q : Space → ℝ) (b : Sphere → ℝ) :
    polyAction (fun z w => p z * q w) b =
      fun z => p z * ∫ w : Sphere, b w * q w ∂σ := by
  funext z
  simp only [polyAction, mul_left_comm (b _) (p z), integral_const_mul]

theorem action_add (hf : IsPairPoly f) (hg : IsPairPoly g) (hb : MemLp b 2 σ) :
    polyAction (fun z w => f z w + g z w) b =
      fun z => polyAction f b z + polyAction g b z := by
  funext z
  simp only [polyAction, mul_add, integral_add (hf.integrable hb z) (hg.integrable hb z)]

theorem action (hf : IsPairPoly f) (hb : MemLp b 2 σ) : IsPoly (polyAction f b) := by
  induction hf with
  | term hp _ => rw [action_term]; exact hp.mul (.const _)
  | add hf hg h k => rw [action_add hf hg hb]; exact h.add k

theorem R_action (hf : IsPairPoly f) (hb : MemLp b 2 σ) (i : Fin 3) :
    R i (polyAction f b) = polyAction (rotZ i f) b := by
  induction hf with
  | term hp hq =>
    rw [rotZ_term hp, action_term, action_term]
    funext z
    simp only [R_mul hp (.const _), R_const, mul_zero, add_zero]
  | add hf hg h k =>
    rw [action_add hf hg hb, rotZ_add hf hg, action_add (hf.rot₁ _) (hg.rot₁ _) hb]
    funext z
    rw [R_add (hf.action hb) (hg.action hb), h, k]

theorem A_action (hf : IsPairPoly f) (hb : MemLp b 2 σ) :
    A (polyAction f b) = polyAction (lapZ f) b := by
  funext z
  have hi (i : Fin 3) : Integrable (fun w : Sphere => b w * rotZ i (rotZ i f) z w) σ :=
    ((hf.rot₁ i).rot₁ i).integrable hb z
  change -(∑ i, R i (R i (polyAction f b)) z) =
    ∫ w : Sphere, b w * -(∑ i, rotZ i (rotZ i f) z w) ∂σ
  simp only [R_action hf hb, R_action (hf.rot₁ _) hb, polyAction, mul_neg,
    Finset.mul_sum, integral_neg, integral_finsetSum _ (fun i _ => hi i)]

theorem pairing (hf : IsPairPoly f) (ha : MemLp a 2 σ) (hb : MemLp b 2 σ) :
    (∫ z : Sphere, a z * polyAction f b z ∂σ) =
      ∫ p : Sphere × Sphere, a p.1 * b p.2 * f p.1 p.2 ∂pairMeasure := by
  rw [integral_prod _ (integrable_mul_kernel ha hb hf.continuous)]
  simp only [polyAction, mul_assoc, integral_const_mul]

end IsPairPoly

/-- Finite linearity of the sum of negative squares of the rotations. -/
theorem A_sum {ι : Type*} (s : Finset ι) {p : ι → Space → ℝ}
    (hp : ∀ i ∈ s, IsPoly (p i)) (z : Space) :
    A (fun w => ∑ i ∈ s, p i w) z = ∑ i ∈ s, A (p i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [A, R]
  | @insert a s ha ih =>
    have h : ∀ i ∈ s, IsPoly (p i) := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha, A_add (hp a (Finset.mem_insert_self _ _))
      (IsPoly.sum s h), ih h]

end Curvature.Angular
