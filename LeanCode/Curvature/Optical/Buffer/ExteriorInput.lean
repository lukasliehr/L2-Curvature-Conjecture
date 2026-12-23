import Curvature.Exterior.PhaseInput
import Curvature.Measure.MetricWeights.Cartesian
import Curvature.Optical.Buffer.ExteriorFields
import Curvature.Optical.PhaseSlab.SliceGradient

/-!
# Maximality, lengths and the phase in the Cartesian fields

For `st:fm093-2:prepared-buffer` (4). The trace of the second form, the slice volume and the lengths
of slice gradients of the Cartesian fields are those of the slab. The increasing phase of a buffer
slab satisfies `u_t = n√(pᵀg⁻¹p)` with nonzero momentum `p = D_xu`, so an affine exterior value at
the initial time makes it an input of `st:a16-exterior:phase`.
-/

open Filter Set Manifold IsManifold Module Matrix MeasureTheory
open scoped Curvature.Optical.Slab ContDiff Manifold Topology RealInnerProductSpace
  Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open NormalData (column column_apply column_norm momentum Model)
open Parabolic.Graph (gradientLength metricGradient)
open Sobolev (axis classicalGradient)

/-- Raising an index with a positive form is multiplication by the inverse matrix. -/
theorem coef_inverse {F : Form Space} (hs : ∀ v w, F v w = F w v)
    (hd : (coefMatrix F).PosDef) (p : Space →L[ℝ] ℝ) :
    F.inverse p = euclideanOperator (coefMatrix F)⁻¹ (column p) := by
  have hi : F.IsInvertible := by
    have h := RicciCoordinates.form_invertible hd.det_pos.ne'
    rwa [form_eq] at h
  refine hi.injective (ContinuousLinearMap.ext fun w => ?_)
  rw [hi.self_apply_inverse,hs]
  have h : F w (euclideanOperator (coefMatrix F)⁻¹ (column p)) = ⟪w,euclideanOperator (coefMatrix F)
      (euclideanOperator (coefMatrix F)⁻¹ (column p))⟫ := by
    conv_lhs => rw [← form_coef F]
    exact (NormalizedPhase.form_apply _ _ _).trans (by rw [form_coef]; rfl)
  rw [h,← euclideanOperator_mul,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hd.det_pos.ne'),euclideanOperator_one,real_inner_comm,column_apply]

theorem gradient_column (f : Space → ℝ) (x : Space) :
    classicalGradient f x = column (fderiv ℝ f x) := by
  ext i
  have h := column_apply (fderiv ℝ f x) (axis i)
  rw [real_inner_comm] at h
  change fderiv ℝ f x (axis i) = _
  rw [← h]
  simp [axis,EuclideanSpace.inner_single_left]

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) (e : ℕ → ℝ) {t : ℝ}

theorem coef_definite (ht : t ∈ Icc 0 S) (x : Space) :
    (coefMatrix (B.slab.slice (t,x))).PosDef := by
  rw [← B.fields_spatial (fun _ => 0) ht]
  exact B.fields_definite (fun _ => 0) (z := Einstein.point t x) ht

/-- The mean curvature is the metric trace of the coefficients of the second form. -/
theorem fields_trace (ht : t ∈ Icc 0 S) (x : Space) :
    Einstein.ConstraintFields.trace ((B.fields e).spatial t) ((B.fields e).k t) x =
      B.slab.mean (t,x) := by
  let F := B.slab.slice (t,x)
  have hs : ∀ v w, F v w = F w v := B.slice_symm ht x
  have hi : F.IsInvertible := by
    have h := RicciCoordinates.form_invertible (B.coef_definite ht x).det_pos.ne'
    rwa [form_eq] at h
  have hg : Chart.IsMetricOn (fun _ : Space => F) univ :=
    ⟨isOpen_univ,contDiffOn_const,fun _ _ => hs,fun _ _ => hi⟩
  have hG : Chart.gram F (RicciCoordinates.basis 3) = coefMatrix F := by
    ext i j
    rw [Chart.gram_apply,RicciCoordinates.basis_apply,RicciCoordinates.basis_apply]
    rfl
  rw [mean,Chart.traceL_eq_sum _ (RicciCoordinates.basis 3),Einstein.ConstraintFields.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hg.coord_inverse_gram (mem_univ x) (RicciCoordinates.basis 3)
    (((B.slab.slice (t,x)).inverse.comp (B.slab.k (t,x))) (RicciCoordinates.basis 3 i)) i
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hG,B.fields_spatial e ht,B.fields_k e ht]
  refine congrArg _ ?_
  change _ = F (F.inverse (B.slab.k (t,x) (RicciCoordinates.basis 3 i))) _
  rw [hi.self_apply_inverse,RicciCoordinates.basis_apply,RicciCoordinates.basis_apply]
  rfl

theorem fields_maximal (ht : t ∈ Icc 0 S) (x : Space) :
    Einstein.ConstraintFields.trace ((B.fields e).spatial t) ((B.fields e).k t) x = 0 :=
  (B.fields_trace e ht x).trans (B.maximal (t,x) ht)

theorem fields_bounds : ∀ z ∈ (B.fields e).D,
    Weighted.TensorChange.Comparable ((B.fields e).g z).val Λ⁻¹ Λ := by
  intro z hz v
  rw [B.fields_g e hz.1,quadratic_coef]
  exact ⟨B.lower _ hz.1 _ v,B.upper _ hz.1 _ v⟩

theorem fields_range : ∀ z ∈ (B.fields e).D, (B.fields e).n z ∈ Icc (1/2:ℝ) 1 :=
  fun _ hz => B.lapse _ hz.1 _

/-- The measure of the fields is the slice volume. -/
theorem fields_volume (ht : t ∈ Icc 0 S) :
    (B.fields e).μ t = PhaseSlab.sliceVolume B.slab t := by
  rw [PhaseSlab.sliceVolume_eq B.slab (EuclideanSpace.basisFun (Fin 3) ℝ) ht]
  refine Eq.trans ?_ (MetricWeights.volume_eq (B.slab.riemannian t ht)).symm
  rw [Exterior.Fields.μ,Initial.Continuity.dV,MetricWeights.measure]
  refine congrArg _ (funext fun x => ?_)
  rw [B.fields_spatial e ht]
  refine congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => ENNReal.ofReal √M.det) ?_
  ext i j
  rw [MetricWeights.matrix,Chart.gram_apply]
  simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  rfl

theorem grad_matrix (ht : t ∈ Icc 0 S) (f : ℝ × Space → ℝ) (x : Space) :
    B.slab.grad (t,x) f = euclideanOperator (coefMatrix (B.slab.slice (t,x)))⁻¹
      (column (fderiv ℝ (fun y => f (t,y)) x)) := by
  rw [← coef_inverse (B.slice_symm ht x) (B.coef_definite ht x)]
  change gradient 𝓘(ℝ,Space) (B.slab.h t) (fun y => f (t,y)) x = _
  rw [gradient,mvfderiv,mfderiv_eq_fderiv]
  rfl

/-- The lengths of slice gradients agree. -/
theorem fields_gradient (ht : t ∈ Icc 0 S) (f : ℝ × Space → ℝ) (x : Space) :
    gradientLength ((B.fields e).spatial t) (fun y => f (t,y)) x =
      B.slab.length (t,x) (B.slab.grad (t,x) f) := by
  have h : metricGradient ((B.fields e).spatial t) (fun y => f (t,y)) x =
      B.slab.grad (t,x) f := by
    rw [metricGradient,B.fields_spatial e ht,gradient_column,B.grad_matrix ht]
  rw [gradientLength,h,B.fields_spatial e ht,form_eq]
  rfl

theorem fields_logLength (ht : t ∈ Icc 0 S) (x : Space) : (B.fields e).logLength t x =
    B.slab.length (t,x) (B.slab.grad (t,x) fun q => Real.log (B.slab.n q)) := by
  rw [← B.fields_gradient e ht]
  refine congrArg (fun f : Space → ℝ => gradientLength ((B.fields e).spatial t) f x) ?_
  exact funext fun y => congrArg Real.log (B.fields_lapse e t y)

theorem u_smooth : Slab.SmoothParam Model (Icc 0 S) B.u :=
  NormalData.param_iff_angles.mpr fun ξ hξ t ht x θ hθ _ =>
    B.phase.smooth (chartAt Space x) (chart_mem_maximalAtlas x) ξ hξ t ht x
      (mem_chart_source _ x) θ ⟨hθ,mem_univ _⟩

theorem momentum_ne_zero (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    momentum B.u t x θ ≠ 0 := by
  intro h
  have h1 : fderiv ℝ (fun y => B.u (t,y,θ)) x = 0 := by
    rw [← norm_eq_zero,← column_norm]
    exact norm_eq_zero.mpr h
  refine PhaseSlab.dx_ne_zero B.phase (p := (t,x)) ht (mem_univ θ) ?_
  rw [PhaseSlab.dx,mvfderiv,mfderiv_eq_fderiv]
  exact h1

/-- The eikonal equation in the form `u_t = n√(pᵀGp)` with `p = D_xu` and `G = g⁻¹`. -/
theorem u_equation (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    HasDerivWithinAt (fun s => B.u (s,x,θ)) ((B.fields e).lapse t x *
      √(Exterior.Star.μ ((B.fields e).spatial t x)⁻¹ (momentum B.u t x θ))) (Icc 0 S) t := by
  have h1 := NormalData.time_derivative B.u_smooth ht x θ
  have h2 : (B.slab.n (t,x))⁻¹ * derivWithin (fun s => B.u (s,x,θ)) (Icc 0 S) t =
      B.slab.length (t,x) (B.phase.gradU (t,x) θ) := B.phase.equation (t,x) ht θ (mem_univ _)
  have hn := (B.slab.positive t ht x).ne'
  have h3 : B.phase.gradU (t,x) θ = euclideanOperator (coefMatrix (B.slab.slice (t,x)))⁻¹
      (momentum B.u t x θ) := B.grad_matrix ht (B.phase.phase θ) x
  have h4 : B.slab.slice (t,x) (B.phase.gradU (t,x) θ) (B.phase.gradU (t,x) θ) =
      Exterior.Star.μ (coefMatrix (B.slab.slice (t,x)))⁻¹ (momentum B.u t x θ) := by
    rw [PhaseSlab.grad_pair B.phase (p := (t,x)) ht,PhaseSlab.dx,mvfderiv,mfderiv_eq_fderiv,
      Exterior.Star.μ,← h3]
    exact (column_apply (fderiv ℝ (fun y => B.u (t,y,θ)) x) _).symm
  rw [B.fields_lapse,B.fields_spatial e ht,← h4]
  change HasDerivWithinAt _ (B.slab.n (t,x) * B.slab.length (t,x) (B.phase.gradU (t,x) θ)) _ _
  rwa [← h2,mul_inv_cancel_left₀ hn]

/-- An increasing phase with affine exterior initial values is an input of the exterior phase
estimates on the fields of its slab. -/
theorem phase_input {R₀ : ℝ} (hR : 1 ≤ R₀)
    (ha : ∀ x : Space, R₀ < ‖x‖ → ∀ θ : Sphere, B.u (0,x,θ) = ⟪x,θ.val⟫) :
    Exterior.PhaseInput (B.fields e) R₀ B.u :=
  ⟨hR,B.u_smooth,fun _ ht x θ => B.momentum_ne_zero ht x θ,
    fun _ ht x θ => B.u_equation e ht x θ,ha⟩

end BufferSlab
end Curvature.Optical.Buffer
