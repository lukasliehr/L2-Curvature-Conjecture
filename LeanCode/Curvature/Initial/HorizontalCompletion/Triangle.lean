import Curvature.Initial.HorizontalTensor

/-!
# The triangle inequality in the complex metric and its two-column norm
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCompletion
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open ForcedStrip
open ForcedStrip.Norms (Horizontal size)
open ForcedStrip.Leaf (Row RepresentsC ComplexField Columns part combined pull tensorSize lpRow
  SmoothRow MeasurableRow TestRow derivativeColumns columnSize columnNorm hRow Completed)
open HorizontalCalculus (LeafData)
open HorizontalTensor (tensor_nonneg column_nonneg cost)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {r t : ℕ}

private theorem pair {x y a b c e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : x ≤ a + b) (hv : y ≤ c + e) :
    combined x y ≤ combined a c + combined b e := by
  have hh : a*b+c*e ≤ combined a c * combined b e := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [combined,combined,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a*e-c*b)]
  apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [add_sq]
  unfold combined at *
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  nlinarith only [sq_le_sq' (by linarith : -(a+b) ≤ x) hu,
    sq_le_sq' (by linarith : -(c+e) ≤ y) hv,hh]

theorem tensor_triangle (g : Field) (u v : ComplexField r t) (x : Ambient) :
    tensorSize g (u+v) x ≤ tensorSize g u x + tensorSize g v x := by
  have hh (f : ℂ → ℝ) (hf : ∀ a b, f (a + b) = f a + f b) :
      Norms.magnitude g (part f (u+v)) x ≤
        Norms.magnitude g (part f u) x + Norms.magnitude g (part f v) x := by
    have he (A B) : Norms.change A B (part f (u+v) x) =
        Norms.change A B (part f u x) + Norms.change A B (part f v x) := by
      have ha : (part f (u+v) x).ofLp = (part f u x).ofLp + (part f v x).ofLp :=
        funext fun _ => hf _ _
      rw [Norms.change,ha,Matrix.mulVec_add]
      rfl
    unfold Norms.magnitude Norms.length
    rw [he]
    exact norm_add_le _ _
  exact pair (Norms.length_nonneg _ _) (Norms.length_nonneg _ _)
    (hh _ Complex.add_re) (hh _ Complex.add_im)

theorem column_triangle (g : Field) (a b : Columns r t) (x : Ambient) :
    columnSize g (a+b) x ≤ columnSize g a x + columnSize g b x := by
  simp only [columnSize,Fin.sum_univ_two,Pi.add_apply]
  exact pair (tensor_nonneg ..) (tensor_nonneg ..) (tensor_triangle ..) (tensor_triangle ..)

theorem tensor_neg (g : Field) (u : ComplexField r t) (x : Ambient) :
    tensorSize g (-u) x = tensorSize g u x := by
  have hh (f : ℂ → ℝ) (hf : ∀ a, f (-a) = -f a) :
      Norms.magnitude g (part f (-u)) x = Norms.magnitude g (part f u) x := by
    have he (A B) : Norms.change A B (part f (-u) x) = -Norms.change A B (part f u x) := by
      have ha : (part f (-u) x).ofLp = -(part f u x).ofLp := funext fun _ => hf _
      rw [Norms.change,ha,Matrix.mulVec_neg]
      rfl
    unfold Norms.magnitude Norms.length
    rw [he,norm_neg]
  rw [tensorSize,hh _ Complex.neg_re,hh _ Complex.neg_im]
  rfl

theorem column_neg (g : Field) (a : Columns r t) (x : Ambient) :
    columnSize g (-a) x = columnSize g a x := by
  simp only [columnSize,Pi.neg_apply,tensor_neg]

end Curvature.Initial.HorizontalCompletion
