import Curvature.Initial.Annulus.Auxiliary.Geometric.Basic

/-!
# Pointwise coordinate estimates for curvature and the derivative of k

For `st:initial-defects:aux` every differentiated connection
contains either two first derivatives of the metric or one second
derivative. The covariant derivative retains both slot corrections.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Geometric
open Parabolic.Graph (Field Ambient)
open Parabolic.Continuation (Data)
open RicciCoordinates (Mat Jet grad hess part entry_le L G D dG Γ field)
open RicciCoordinates (axis)
set_option maxHeartbeats 450000

private theorem product {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b :=
  (abs_mul x y).le.trans (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

private theorem diff {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x-y| ≤ a+b := by
  rw [sub_eq_add_neg]
  exact (abs_add_le ..).trans (add_le_add hx (by rwa [abs_neg]))

private theorem connection {B : Mat 3} {H : Jet 3} {u v : ℝ}
    (hb : ∀ i j, |B i j| ≤ u) (hh : ∀ i j k, |H i j k| ≤ v) (i j k : Fin 3) :
    |G B H i j k| ≤ (9/2:ℝ)*u*v := by
  have hl (a) : |L H j k a| ≤ 3*v :=
    (diff ((abs_add_le ..).trans (add_le_add (hh j k a) (hh k j a)))
      (hh a j k)).trans_eq (by ring)
  exact (product (show |(1/2:ℝ)| ≤ 1/2 by norm_num)
    (sum3 fun a => product (hb i a) (hl a))).trans_eq (by ring)

variable {g k : Field} (h : Data 1 (1/2) 2 g k)
include h

theorem gamma (x : Ambient) (a i j : Fin 3) :
    |Γ g a i j x| ≤ 18*first g k x :=
  (connection (inverse_le h x) (grad_le g k x) a i j).trans_eq (by ring)

theorem gamma_derivative (x : Ambient) (p a i j : Fin 3) :
    |part p (Γ g a i j) x| ≤ 648*(first g k x * first g k x) + 18*second g k x := by
  have hd (r t) : |D (g x)⁻¹ (grad g x) p r t| ≤ 144 * first g k x := by
    rw [RicciCoordinates.D_apply,abs_neg]
    exact (sum3 fun e => sum3 fun c =>
      product (product (inverse_le h x r c) (grad_le g k x p c e))
        (inverse_le h x e t)).trans_eq (by ring)
  rw [(patch h).metric₂.Γ_part (mem_univ x),dG]
  exact ((abs_add_le ..).trans (add_le_add (connection hd (grad_le g k x) a i j)
    (connection (inverse_le h x) (hess_le g k x p) a i j))).trans_eq (by ring)

theorem ricci (x : Ambient) (i j : Fin 3) :
    |Chart.ricci (field g) x (axis i) (axis j)| ≤ 10000 * majorant g k x := by
  rw [← RicciCoordinates.ricci_chart (patch h).metric₂ (patch h).smooth_metric (mem_univ x),
    RicciCoordinates.ricci,Matrix.of_apply]
  have h₁ := diff (sum3 fun a => gamma_derivative h x a a i j)
    (sum3 fun a => gamma_derivative h x i a a j)
  have h₂ := sum3 fun a => sum3 fun b => product (gamma h x a a b) (gamma h x b i j)
  have h₃ := sum3 fun a => sum3 fun b => product (gamma h x a i b) (gamma h x b a j)
  refine (diff ((abs_add_le ..).trans (add_le_add h₁ h₂)) h₃).trans ?_
  unfold majorant
  linarith [first_nonneg g k x,second_nonneg g k x,mul_self_nonneg (first g k x)]

theorem covariant (x : Ambient) (i l j : Fin 3) :
    |Chart.formD (field g) (field k) x (axis i) (axis l) (axis j)| ≤ 108 * majorant g k x := by
  rw [← (patch h).covariant_eq (mem_univ x),Einstein.ConstraintFields.covariant,
    RicciCoordinates.part_coord (h.tensor.differentiable (by simp) x)]
  have h₁ := sum3 fun a => product (gamma h x a i l) (tensor_le g k x a j)
  have h₂ := sum3 fun a => product (gamma h x a i j) (tensor_le g k x l a)
  refine (diff (diff (tensor_grad_le g k x i l j) h₁) h₂).trans ?_
  unfold majorant
  linarith [first_nonneg g k x,second_nonneg g k x]

end Curvature.Initial.Annulus.Auxiliary.Geometric
