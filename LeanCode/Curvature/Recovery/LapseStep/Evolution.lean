import Curvature.ClassicalLapse.Family
import Curvature.Geometry.Bochner.Tensor
import Curvature.Harmonic.ChartBounds.Coordinates
import Curvature.Hypersurface.SignedTraces
import Curvature.Recovery.LapseStep.Geometry

/-!
# The second evolution equation in Cartesian components

For Proposition `st:classical-lapse:jets`. In the identity chart of `ℝ³` the right side
`-∇²n + n (Ric - 2k²)` of the evolution equation for `k` is a sum of contractions of the matrices of
`g⁻¹` and `k`, the coordinate Christoffel symbols of g, their first partial derivatives, and the
first two derivatives of the lapse.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Recovery.LapseStep

open Coulomb (Mat₃)
open RicciCoordinates (Γ part)
open Sobolev (axis)
open Terminal (components)
open Terminal.Budget (basis_refl chart_mem matrix_refl)
open Weighted (X)

variable {g k : BilinearField 𝓘(ℝ,X) X}

theorem coefficients_identity (g : BilinearField 𝓘(ℝ,X) X) :
    Atlas.coefficients (OpenPartialHomeomorph.refl X) g = fun x => (g x : Chart.Form X) :=
  _root_.Curvature.Temporal.Interior.coefficients_refl (E := X) fun y => g y

/-- The matrix of a smooth metric in the identity chart. -/
theorem components_two (hg : IsRiemannian 𝓘(ℝ,X) g) :
    RicciCoordinates.Metric₂ (components g) univ ∧ ContDiffOn ℝ ∞ (components g) univ := by
  have h₁ := Harmonic.metricMatrix_two hg chart_mem
  have h₂ := Harmonic.smooth_metricMatrix hg chart_mem
  rw [matrix_refl] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The Christoffel symbols of the matrix are those of the metric. -/
theorem christoffel_components (hg : IsRiemannian 𝓘(ℝ,X) g) (x : X) (c i j : Fin 3) :
    Γ (components g) c i j x = Chart.christoffel
      (Atlas.coefficients (OpenPartialHomeomorph.refl X) g) x (axis i) (axis j) c := by
  obtain ⟨h₁, h₂⟩ := components_two hg
  have h := RicciCoordinates.Γ_chart h₁ h₂ (mem_univ x) c i j
  rw [← matrix_refl, Harmonic.field_metricMatrix] at h
  rw [← matrix_refl]
  exact h

/-- A linear functional in Cartesian coordinates. -/
theorem functional_sum (L : X →L[ℝ] ℝ) (w : X) : L w = ∑ b, w b * L (axis b) := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w).symm
  rw [map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rfl

theorem basis_axis (i : Fin 3) : (Initial.basis i : X) = axis i := by
  rw [Initial.basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

/-- The Hessian in components, `∂_i∂_j f - Γ^c_{ij} ∂_c f`. -/
theorem hessian_components (hg : IsRiemannian 𝓘(ℝ,X) g) {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (x : X)
    (i j : Fin 3) : ClassicalLapse.hessian hg f x (axis i) (axis j) =
      part i (part j f) x - ∑ c, Γ (components g) c i j x * part c f x := by
  have h := Bochner.hessian_inChart hg.toSmoothMetric chart_mem hf.contMDiff Initial.basis ![i,j]
    (mem_univ x)
  have h₁ := Tensor.inChart_apply Initial.basis chart_mem (mem_univ x)
    (Tensor.hessian Initial.basis hg.toSmoothMetric f) Fin.elim0 ![i,j]
  rw [basis_refl, Tensor.components_eq_evaluate] at h₁
  have h₂ : (Initial.basis : Fin 3 → X) ∘ ![i,j] = ![axis i,axis j] := by
    funext l
    fin_cases l <;> exact basis_axis _
  have h₃ : ClassicalLapse.hessian hg f x (axis i) (axis j) =
      Tensor.evaluate Fin.elim0 ((Initial.basis : Fin 3 → X) ∘ ![i,j])
        (Tensor.hessian Initial.basis hg.toSmoothMetric f x) := by
    rw [h₂]
    rfl
  have h₄ : ClassicalLapse.hessian hg f x (axis i) (axis j) =
      Chart.scalarHessian (Atlas.coefficients (OpenPartialHomeomorph.refl X) g) f x (axis i)
        (axis j) := by
    rw [h₃, ← basis_axis i, ← basis_axis j]
    refine Eq.trans ?_ (h₁.symm.trans h)
    refine congrArg (fun a => Tensor.evaluate a _ _) (funext fun l => l.elim0)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  rw [h₄, Chart.scalarHessian, Chart.oneFormD_apply]
  refine congrArg₂ (· - ·) ?_ ?_
  · have h₅ := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (axis j) x)).fderiv
    refine Eq.trans ?_ (DFunLike.congr_fun h₅ (axis i)).symm
    simp
  · set v := Chart.christoffel (Atlas.coefficients (OpenPartialHomeomorph.refl X) g) x (axis i)
      (axis j) with hv
    conv_lhs => rw [← (RicciCoordinates.basis 3).sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [christoffel_components hg, ← hv, map_smul, smul_eq_mul, RicciCoordinates.basis_repr,
      RicciCoordinates.basis_apply]
    rfl

/-- The Ricci tensor in components. -/
theorem ricci_components (hg : IsRiemannian 𝓘(ℝ,X) g) (x : X) (i j : Fin 3) :
    hg.ricciValue x (axis i) (axis j) = RicciCoordinates.ricci (components g) x i j := by
  have h := (Hypersurface.traces_inChart hg.toSmoothMetric chart_mem (mem_univ x)).1 (axis i)
    (axis j)
  have hd (v : X) : Atlas.differential chart_mem (mem_univ x) v = v := by
    have h₁ := Atlas.differential_symm_apply chart_mem (mem_univ x) v
    have h₂ : mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (id : X → X) x v = v := by
      rw [mfderiv_id]
      rfl
    have h₃ : (Atlas.differential chart_mem (mem_univ x)).symm v = v := h₁.trans h₂
    exact (ContinuousLinearEquiv.symm_apply_eq _).mp h₃ |>.symm
  rw [← matrix_refl, Harmonic.metricMatrix_ricci hg chart_mem (mem_univ x)]
  refine h.trans ?_
  exact congrArg₂ (fun u v : X => Chart.ricci
    (Atlas.coefficients (OpenPartialHomeomorph.refl X) g) x u v) (hd _) (hd _)

/-- The square `k_{ia} g^{ab} k_{jb}` in components. -/
theorem square_components (hg : IsRiemannian 𝓘(ℝ,X) g) (x : X) (i j : Fin 3) :
    ClassicalLapse.square g k x (axis i) (axis j) =
      ∑ a, ∑ b, components k x j a * (components g x)⁻¹ a b * components k x i b := by
  set v : X := (g x).inverse (k x (axis j)) with hv
  have h₁ : g x v = k x (axis j) := (hg.toSmoothMetric.invertible x).self_apply_inverse _
  have hs (B : BilinearField 𝓘(ℝ,X) X) (u w : X) : B x u w = ∑ b, w b * B x u (axis b) :=
    functional_sum (B x u) w
  have h₂ : v.ofLp ᵥ* components g x = components k x j := by
    funext a
    change ∑ b, v b * g x (axis b) (axis a) = k x (axis j) (axis a)
    rw [← h₁, hg.symm x v (axis a), hs g (axis a) v]
    exact Finset.sum_congr rfl fun b _ => by rw [hg.symm x (axis b) (axis a)]
  have hu : IsUnit (components g x).det :=
    isUnit_iff_ne_zero.mpr ((components_two hg).1.inv x (mem_univ x))
  have h₃ : v.ofLp = components k x j ᵥ* (components g x)⁻¹ := by
    rw [← h₂, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  change k x (axis i) v = _
  rw [hs k (axis i) v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul]
  exact congrArg (· * k x (axis i) (axis b)) (congrFun h₃ b)

/-- The entry `(i,j)` of `-∇²n + n (Ric - 2k²)` in terms of the matrices of the metric and of the
second form and of the lapse. -/
def secondRate (G K : X → Mat₃) (n : X → ℝ) (i j : Fin 3) (x : X) : ℝ :=
  -(part i (part j n) x - ∑ c, Γ G c i j x * part c n x) +
    n x * (RicciCoordinates.ricci G x i j - 2 * ∑ a, ∑ b, K x j a * (G x)⁻¹ a b * K x i b)

/-- The right side of the second evolution equation in components. -/
theorem secondRate_eq (hg : IsRiemannian 𝓘(ℝ,X) g) {n : X → ℝ} (hn : ContDiff ℝ ∞ n) (x : X)
    (i j : Fin 3) : -ClassicalLapse.hessian hg n x (axis i) (axis j) + n x *
      (hg.ricciValue x (axis i) (axis j) - 2 * ClassicalLapse.square g k x (axis i) (axis j)) =
        secondRate (components g) (components k) n i j x := by
  rw [hessian_components hg hn, ricci_components hg, square_components hg]
  rfl

end Curvature.Recovery.LapseStep
