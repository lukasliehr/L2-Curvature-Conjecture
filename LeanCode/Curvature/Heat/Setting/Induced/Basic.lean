import Curvature.Heat.Plane.Parts.Identity

/-!
# The induced connection on the old covector slot

For `st:heat-b:setting` (5), keep the actual smooth bundle
and its complexification. The coordinate formulas do not use
the Borel frame defining the Hilbert norms.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped ENNReal Bundle ContDiff Topology Manifold ComplexConjugate
noncomputable section

namespace Curvature.Heat.Plane.BundleData

open Sobolev (axis)

variable (B : BundleData) {c : ℝ} (P : Comparable c)
    {z w : B.Form} {s : B.Section} {U : Set X}

theorem induced_add (hz : B.FormSmooth z) (hw : B.FormSmooth w)
    (x : X) (i j : Fin 2) :
    B.induced P (z+w) x i j = B.induced P z x i j + B.induced P w x i j := by
  have he : (fun y => (z+w) y j) = (fun y => z y j) + (fun y => w y j) := rfl
  rw [induced,he,induced,induced,cov,cov,cov,
    B.along_add isOpen_univ (mem_univ x) (hz j) (hw j)]
  simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
  abel

theorem induced_smul (hz : B.FormSmooth z) (a : ℂ) (x : X) (i j : Fin 2) :
    B.induced P (a • z) x i j = a • B.induced P z x i j := by
  have he : (fun y => (a • z) y j) = a • (fun y => z y j) := rfl
  rw [induced,he,induced,cov,cov,B.along_smul isOpen_univ (mem_univ x) (hz j)]
  simp only [Pi.smul_apply,smul_sub,Finset.smul_sum,smul_comm a]

theorem induced_smooth_on (ho : IsOpen U)
    (hz : ∀ k, B.SmoothOn (fun y => z y k) U) (i j : Fin 2) :
    B.SmoothOn (fun x => B.induced P z x i j) U := by
  let r (k : Fin 2) := B.weight (P.Γ k i j) (fun y => z y k)
  have hr (k : Fin 2) : B.SmoothOn (r k) U :=
    B.smooth_weight (P.Γ_smooth k i j).contDiffOn (hz k)
  have he : (fun x => B.induced P z x i j) =
      (fun x => B.cov (fun y => z y j) x i) + (-1:ℂ) • (r 0 + r 1) := by
    funext x
    simp only [induced,Fin.sum_univ_two,Pi.add_apply,Pi.neg_apply,neg_smul,one_smul,
      sub_eq_add_neg,r,weight]
  rw [he]
  exact (B.smooth_cov ho (hz j) i).add (((hr 0).add (hr 1)).smul _)

theorem induced_smooth (hz : B.FormSmooth z) (i j : Fin 2) :
    B.SmoothOn (fun x => B.induced P z x i j) univ :=
  B.induced_smooth_on P isOpen_univ hz i j

theorem induced_single (i : Fin 2) (w : B.tests) (x : X) (l j : Fin 2) :
    B.induced P (fun y k => if i = k then w.val y else 0) x l j =
      (if i = j then B.cov w.val x l else 0) - (P.Γ i l j x : ℂ) • w.val x := by
  rw [induced,Finset.sum_eq_single i]
  · by_cases h : i = j
    · simp [h]
    · simp [h,cov]
      exact B.along_zero x (axis l)
  · intro k _ h
    rw [if_neg h.symm,smul_zero]
  · simp

end Curvature.Heat.Plane.BundleData
