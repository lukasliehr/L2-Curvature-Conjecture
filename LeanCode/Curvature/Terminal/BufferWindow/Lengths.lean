import Curvature.Coulomb.Data.LeafSplitting
import Curvature.Coulomb.Restart.Hessian
import Curvature.Geometry.IsometricPullbacks
import Curvature.Strategy.NormalGraph.SecondDerivative

/-!
# Lengths of forms and gradients under isometries

For `st:fd198-2:buffer-data`. An isometry of Riemannian three-manifolds preserves the lengths of a
pulled back bilinear form, of its covariant derivative, of the gradient of a pulled back function
and of the derivative of this gradient. On `ℝ³` with a smooth metric the length of a bilinear form
and of its covariant derivative, computed from the form with values in ℝ, are the ones of the
associated tensor. The traces agree as well.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Function
open scoped ENNReal ContDiff Topology Manifold
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.BufferWindow

open Coulomb (cov derivativeLength formField length length_nonneg vectorLength)
open DivCurl (blockNorm frame_nonempty tensorThree threeNorm)
open Harmonic (X)
open IsometricPullback (pull tangent tangent_apply)
open Tensor (ofFormField)

local notation "I" => 𝓘(ℝ,X)
local notation "B" => Initial.basis

/-! ### Isometries -/

section Isometry

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace X M]
    [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ M] [IsManifold 𝓘(ℝ,X) ∞ N]
    (e : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) M N ∞) {g k : BilinearField 𝓘(ℝ,X) M}
    {h l : BilinearField 𝓘(ℝ,X) N} (hg : IsRiemannian 𝓘(ℝ,X) g) (hh : IsRiemannian 𝓘(ℝ,X) h)
    (he : inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) e h = g)

include he

/-- An isometry preserves the length of a bilinear form. -/
theorem form_length (hk : inducedField I I e l = k) (p : M) :
    hg.tensorNorm (ofFormField k p) = hh.tensorNorm (ofFormField l (e p)) := by
  rw [IsometricPullback.form e hk,IsometricPullback.tensorNorm e hg hh he]

/-- An isometry preserves the length of the covariant derivative of a bilinear form. -/
theorem form_derivative_length (hk : inducedField I I e l = k)
    (hl : Tensor.RegularOn B ∞ (ofFormField l) univ) (p : M) :
    hg.tensorNorm (Tensor.covariantDerivative B hg.toSmoothMetric (ofFormField k) p) =
      hh.tensorNorm (Tensor.covariantDerivative B hh.toSmoothMetric (ofFormField l) (e p)) := by
  rw [IsometricPullback.form e hk,IsometricPullback.covariantDerivative e hg hh he B hl,
    IsometricPullback.tensorNorm e hg hh he]

variable {f : N → ℝ}

include hg hh in
/-- The gradients of a function and of its pullback correspond. -/
theorem gradient_pull (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (p : M) :
    mfderiv I I e p (gradient I g (f ∘ e) p) = gradient I h f (e p) := by
  refine hh.toSmoothMetric.nondegenerate _ (ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨u,rfl⟩ := (tangent e p).surjective w
  rw [tangent_apply,← IsometricPullback.metric_apply e he,hg.toSmoothMetric.gradient_pairing,
    hh.toSmoothMetric.gradient_pairing]
  exact mfderiv_comp_apply p (hf (e p)) (e.mdifferentiable (by simp) p) u

include hg hh in
/-- An isometry preserves the length of the gradient of a function. -/
theorem gradient_length (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (p : M) :
    vectorLength g (gradient I g (f ∘ e)) p = vectorLength h (gradient I h f) (e p) := by
  rw [vectorLength,vectorLength,IsometricPullback.metric_apply e he,
    gradient_pull e hg hh he hf]

omit he [IsManifold 𝓘(ℝ,X) ∞ N] in
theorem scalar_pull (f : N → ℝ) : pull e (Tensor.scalar X f) = Tensor.scalar X (f ∘ e) := by
  funext p
  haveI := tangent_finite I p
  let b := finBasis ℝ (TangentSpace I p)
  apply (Tensor.components b 0 0).injective
  funext i
  obtain ⟨i,j⟩ := i
  rw [IsometricPullback.components,Tensor.scalar_component,Tensor.scalar_component]
  exact (LinearEquiv.apply_symm_apply _ _).trans (LinearEquiv.apply_symm_apply _ _).symm

/-- An isometry preserves the Hessian of a function. -/
theorem hessian_length (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (p : M) :
    hg.tensorNorm (Tensor.hessian B hg.toSmoothMetric (f ∘ e) p) =
      hh.tensorNorm (Tensor.hessian B hh.toSmoothMetric f (e p)) := by
  have hs := Tensor.smooth_scalar B isOpen_univ hf.contMDiffOn
  rw [Tensor.hessian,Tensor.hessian,← scalar_pull,
    IsometricPullback.covariantDerivative e hg hh he B hs,
    IsometricPullback.covariantDerivative e hg hh he B
      (Tensor.smooth_covariantDerivative hh.toSmoothMetric isOpen_univ hs),
    IsometricPullback.tensorNorm e hg hh he]

omit he in
/-- The length of the derivative of a gradient is the length of the Hessian. -/
theorem derivative_hessian {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (p : M) :
    derivativeLength hg (gradient I g f) p =
      hg.tensorNorm (Tensor.hessian B hg.toSmoothMetric f p) := by
  have ha := Optical.smooth_gradient hg.toSmoothMetric isOpen_univ hf.contMDiffOn
  refine (Coulomb.length_cov_lower hg ha p).symm.trans ?_
  rw [← Coulomb.differential_lower hg f]
  exact Coulomb.length_hessian hg hf p

/-- An isometry preserves the length of the derivative of a gradient. -/
theorem gradient_derivative_length (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (p : M) :
    derivativeLength hg (gradient I g (f ∘ e)) p =
      derivativeLength hh (gradient I h f) (e p) := by
  rw [derivative_hessian hg (hf.comp e.contMDiff),derivative_hessian hh hf,
    hessian_length e hg hh he hf]

end Isometry

/-! ### Forms with values in ℝ and tensors -/

section Forms

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
    {g : BilinearField 𝓘(ℝ,X) M} (hg : IsRiemannian 𝓘(ℝ,X) g)

/-- The length of a bilinear form is the length of its tensor. -/
theorem length_form (k : BilinearField I M) (p : M) :
    length hg (formField k) p = hg.tensorNorm (ofFormField k p) := by
  haveI := tangent_finite I p
  obtain ⟨b⟩ := frame_nonempty hg (by simp [X]) p
  have hn : hg.tensorNorm (ofFormField k p) = blockNorm _ :=
    DivCurl.tensorNorm_block (L := hg.flat p) (b := b.val) (fun i j => b.property i j) _
  rw [hn,blockNorm,← Real.sqrt_sq (length_nonneg hg _ p),length,
    Sequence.Bundle.length_sq hg b.property,DivCurl.sum_tuples_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (Equiv.funUnique (Fin 1) Spatial).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs,sq_abs,Tensor.ofFormField,DivCurl.tensorBlock_ofBilinear]
  rfl

/-- The trace of a bilinear form is the trace of its tensor. -/
theorem trace_form (k : BilinearField I M) (p : M) :
    Coulomb.traceForm hg (formField k) p = Initial.trace hg k p := by
  let b : Basis (Fin 3) ℝ (TangentSpace I p) := B
  have hG : LinearMap.BilinForm.toMatrix b (g p).toBilinForm =
      Matrix.of fun i j => hg.flat p (b i) (b j) := by
    ext i j
    exact LinearMap.BilinForm.toMatrix_apply _ _ _ _
  rw [Coulomb.traceForm,Sequence.Bundle.trace_contract hg b,Initial.trace_components hg k b,
    sum_apply,hG]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

end Forms

section Cartesian

variable {g : BilinearField 𝓘(ℝ,X) X} (hg : IsRiemannian 𝓘(ℝ,X) g) {k : BilinearField 𝓘(ℝ,X) X}
    (hk : Tensor.RegularOn B ∞ (ofFormField k) univ) (hs : Coulomb.Smooth (formField k))

include hk hs

/-- The covariant derivative of a bilinear form on `ℝ³` and the one of its tensor. -/
theorem cov_form (p : X) (b : Basis (Fin 3) ℝ (TangentSpace I p)) (i j m : Fin 3) :
    tensorThree b (Tensor.covariantDerivative B hg.toSmoothMetric (ofFormField k) p) i j m =
      cov hg.toSmoothMetric (formField k) p ![b i,b j,b m] := by
  have hf (v : X) : SmoothField I (fun _ : X => v) := fun p a _ =>
    ⟨_,_,Coulomb.field_representative contDiff_const a p⟩
  have hc (v : X) : SmoothOn (fun _ : X => v) univ :=
    (contMDiffOn_vectorSpace_iff_contDiffOn (V := fun _ : X => v)).mpr contDiffOn_const
  let Y : Fin 2 → TangentField X X := ![fun _ => b j,fun _ => b m]
  have h₁ := Strategy.NormalGraph.form_derivative hg (c := B) hk.coarea (Y := fun _ => b i)
    (hf (b j)) (hf (b m)) p
  have h₂ := hs.cov_along hg.toSmoothMetric isOpen_univ (mem_univ p) (b i) (Y := Y)
    (fun q => by fin_cases q <;> exact hc _)
  rw [Strategy.NormalGraph.three_insert]
  refine h₁.trans ?_
  have hv : (Fin.cons (b i) fun q => Y q p : Fin 3 → TangentSpace I p) = ![b i,b j,b m] := by
    funext q
    fin_cases q <;> rfl
  rw [hv] at h₂
  rw [h₂,Fin.sum_univ_two,sub_sub]
  rfl

/-- The length of the covariant derivative of a bilinear form on `ℝ³` is the one of its tensor. -/
theorem length_cov_form (p : X) : length hg (cov hg.toSmoothMetric (formField k)) p =
    hg.tensorNorm (Tensor.covariantDerivative B hg.toSmoothMetric (ofFormField k) p) := by
  haveI := tangent_finite I p
  obtain ⟨b⟩ := frame_nonempty hg (by simp [X]) p
  have hn : hg.tensorNorm (Tensor.covariantDerivative B hg.toSmoothMetric (ofFormField k) p) =
      threeNorm _ :=
    DivCurl.tensorNorm_three (L := hg.flat p) (b := b.val) (fun i j => b.property i j) _
  rw [hn,threeNorm,← Real.sqrt_sq (length_nonneg hg _ p),length,
    Sequence.Bundle.length_sq hg b.property,DivCurl.sum_tuples_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (Equiv.funUnique (Fin 1) Spatial).symm.sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Real.norm_eq_abs,sq_abs,cov_form hg hk hs]
  refine congrArg (fun v => cov hg.toSmoothMetric (formField k) p v ^ 2) ?_
  funext q
  fin_cases q <;> rfl

end Cartesian

end Curvature.Terminal.BufferWindow
