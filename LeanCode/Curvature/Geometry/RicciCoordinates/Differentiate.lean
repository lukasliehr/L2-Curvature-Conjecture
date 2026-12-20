import Curvature.Geometry.RicciCoordinates.Algebra

/-!
# Differentiating the coordinate products

The product rules only need two derivatives of the matrix field.
The gauge derivative uses the full inverse derivative in both terms.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates

variable {d : ℕ} {x : X d}

private def HasPart (p : Fin d) (f : X d → ℝ) (a : ℝ) (x : X d) : Prop :=
  DifferentiableAt ℝ f x ∧ part p f x = a

namespace HasPart

variable {p : Fin d} {f g : X d → ℝ} {a b : ℝ}

private theorem add (hf : HasPart p f a x) (hg : HasPart p g b x) :
    HasPart p (fun y => f y + g y) (a + b) x := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [← hf.2, ← hg.2, part, fderiv_fun_add hf.1 hg.1]
  rfl

private theorem sub (hf : HasPart p f a x) (hg : HasPart p g b x) :
    HasPart p (fun y => f y - g y) (a - b) x := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  rw [← hf.2, ← hg.2, part, fderiv_fun_sub hf.1 hg.1]
  rfl

private theorem mul (hf : HasPart p f a x) (hg : HasPart p g b x) :
    HasPart p (fun y => f y * g y) (a * g x + f x * b) x := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  rw [← hf.2, ← hg.2, part, fderiv_fun_mul hf.1 hg.1, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, part, part, add_comm, mul_comm (g x)]

private theorem scale (c : ℝ) (hf : HasPart p f a x) :
    HasPart p (fun y => c * f y) (c * a) x := by
  refine ⟨hf.1.const_mul c, ?_⟩
  rw [← hf.2, part, fderiv_const_mul hf.1]
  rfl

private theorem sum {F : Fin d → X d → ℝ} {a : Fin d → ℝ}
    (h : ∀ i, HasPart p (F i) (a i) x) :
    HasPart p (fun y => ∑ i, F i y) (∑ i, a i) x := by
  refine ⟨DifferentiableAt.fun_sum fun i _ => (h i).1, ?_⟩
  rw [part, fderiv_fun_sum (fun i _ => (h i).1), sum_apply]
  exact Finset.sum_congr rfl fun i _ => (h i).2

end HasPart

namespace Metric₂

variable {g : X d → Mat d} {Ω : Set (X d)} (hg : Metric₂ g Ω) (hx : x ∈ Ω)
include hg hx

private theorem B_part (p a b : Fin d) :
    HasPart p (fun y => (g y)⁻¹ a b) (D (g x)⁻¹ (grad g x) p a b) x := by
  refine ⟨(coord a b).differentiableAt.comp x (hg.inverse_diff hx), ?_⟩
  rw [part_coord (hg.inverse_diff hx), hg.inverse_part hx]

private theorem H_part (p i a b : Fin d) :
    HasPart p (fun y => grad g y i a b) (hess g x p i a b) x :=
  ⟨(coord a b).differentiableAt.comp x (hg.part_diff hx i),
    part_coord (hg.part_diff hx i) p a b⟩

private theorem L_part (p i j l : Fin d) :
    HasPart p (fun y => L (grad g y) i j l) (L (hess g x p) i j l) x :=
  ((hg.H_part hx p i j l).add (hg.H_part hx p j i l)).sub (hg.H_part hx p l i j)

theorem Γ_part (p k i j : Fin d) :
    part p (Γ g k i j) x = dG (g x)⁻¹ (grad g x) (hess g x) p k i j := by
  have hh := HasPart.scale (1/2) (HasPart.sum fun l =>
    (hg.B_part hx p k l).mul (hg.L_part hx p i j l))
  refine hh.2.trans ?_
  simp only [dG, G, Finset.sum_add_distrib, mul_add]

theorem gauge_part (i j : Fin d) :
    part i (gauge g j) x =
      dM (g x)⁻¹ (grad g x) (hess g x) i j - dT (g x)⁻¹ (grad g x) (hess g x) i j := by
  have hh := HasPart.sum fun a => HasPart.sum fun b =>
    (hg.B_part hx i a b).mul ((hg.H_part hx i a b j).sub
      (HasPart.scale (1/2) (hg.H_part hx i j a b)))
  refine hh.2.trans ?_
  simp only [dM, gaugeD, dT, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Metric₂

end Curvature.RicciCoordinates
