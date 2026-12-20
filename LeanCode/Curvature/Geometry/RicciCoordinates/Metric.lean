import Curvature.Geometry.RicciCoordinates.Basic
import Curvature.Geometry.RicciFrames

/-!
# The identity-chart metric and its connection components

For `st:fm019-1:coordinate-ricci`, the matrix field determines a
bilinear metric on the open coordinate domain. Its coordinate basis
is used both for the Gram matrix and for taking derivatives.
-/

open Filter Module Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.RicciCoordinates

variable {d : ℕ}

def basis (d : ℕ) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

theorem basis_apply (i : Fin d) : basis d i = axis i := by
  simp only [basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, axis]

theorem basis_repr (v : X d) (i : Fin d) : (basis d).repr v i = v i := by
  simp only [basis, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

def form (A : Mat d) : Chart.Form (X d) :=
  ∑ i, ∑ j, A i j •
    ((EuclideanSpace.proj i : X d →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : X d →L[ℝ] ℝ))

theorem form_apply (A : Mat d) (u v : X d) :
    form A u v = ∑ i, ∑ j, A i j * (u i * v j) := by
  simp only [form, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rfl

theorem form_axis (A : Mat d) (i j : Fin d) : form A (axis i) (axis j) = A i j := by
  simp [form_apply, axis, mul_ite]

theorem gram_form (A : Mat d) : Chart.gram (form A) (basis d) = A := by
  ext i j
  rw [Chart.gram_apply, basis_apply, basis_apply, form_axis]

theorem form_symm {A : Mat d} (h : A.IsSymm) (u v : X d) : form A u v = form A v u := by
  rw [form_apply, form_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [h.apply i j, mul_comm (u j)]

theorem form_invertible {A : Mat d} (hi : A.det ≠ 0) : (form A).IsInvertible := by
  have hn := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    (B := (form A).toBilinForm) (basis d)).mpr
    (show (Chart.gram (form A) (basis d)).det ≠ 0 by rw [gram_form]; exact hi)
  apply Chart.Form.invertible_of_injective
  intro u v huv
  apply eq_of_sub_eq_zero
  apply hn.1
  intro w
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, huv, sub_self, zero_apply]

def field (g : X d → Mat d) (y : X d) := form (g y)

variable {g : X d → Mat d} {Ω : Set (X d)} {x : X d}

theorem field_regular {n : ℕ∞ω} (hs : ContDiffOn ℝ n g Ω) :
    ContDiffOn ℝ n (field g) Ω := by
  unfold field form
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (coord_regular hs i j).smul contDiffOn_const

theorem field_derivative (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ (field g) x)
    (i j k : Fin d) :
    fderiv ℝ (field g) x (axis i) (axis j) (axis k) = grad g x i j k := by
  have hh := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hf.hasFDerivAt (axis j)) (axis k)
  have he : (fun y => field g y (axis j) (axis k)) = fun y => g y j k :=
    funext fun _ => form_axis _ _ _
  rw [he] at hh
  rw [grad, ← part_coord hg, part, hh.fderiv]
  rfl

theorem chart_metric (hg : Metric₂ g Ω) (hs : ContDiffOn ℝ ∞ g Ω) :
    Chart.IsMetricOn (field g) Ω :=
  ⟨hg.isOpen,field_regular hs,fun y hy => form_symm (hg.symm y hy),
    fun y hy => form_invertible (hg.inv y hy)⟩

theorem Γ_chart (hg : Metric₂ g Ω) (hs : ContDiffOn ℝ ∞ g Ω) (hx : x ∈ Ω) (k i j : Fin d) :
    Γ g k i j x = Chart.christoffel (field g) x (axis i) (axis j) k := by
  have hm := chart_metric hg hs
  have hf := (hm.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have he : Chart.gram (field g x) (basis d) = g x := gram_form _
  rw [← basis_repr, hm.coord_inverse_gram hx, he, Γ, G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [basis_apply, hm.christoffel_lower hx]
  simp only [field_derivative (hg.diff hx) hf, L]
  ring

end Curvature.RicciCoordinates
