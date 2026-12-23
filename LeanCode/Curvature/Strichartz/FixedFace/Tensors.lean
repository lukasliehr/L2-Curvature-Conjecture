import Curvature.Geometry.Bochner.Norm
import Curvature.Introduction.Size.Norm
import Curvature.ProductSlab.SliceHessian

/-!
# The Sobolev bound for slice tensors

For `st:fm149-1:wave-data`(2). The Sobolev constant of a slice is a constant for compactly
supported smooth tensors of every valence, with the metric length and the Levi-Civita derivative.
In rank zero and one the tensor length and the covariant derivative are the Cartesian ones, so the
condition contains the bounds for real scalars and covectors which define a cut.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.FixedFace

open Angular (Space)
open Chart (christoffel)
open ProductSlab (Framed Window)
open Restart.Completed (covariant length length₂ pair_frame pair₂_frame)
open Tensor (RegularOn oneFormEquiv scalarEquiv covariantDerivative)

local notation "S₃" => 𝓘(ℝ,Space)

/-- The Cartesian basis of ℝ³. -/
def cartesian : Basis (Fin 3) ℝ Space := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- The bound `‖U‖₆ ≤ K‖∇U‖₂` on the slices of a window, for compactly supported smooth tensors
with `m` vector slots and `l` covector slots, for all `m` and `l`. -/
def TensorSobolev {S : ℝ} (D : Framed S) (W : Window S) (K : ℝ) : Prop :=
  ∀ (r : W.J) (m l : ℕ) (U : Tensor.Field Space Space m l), RegularOn cartesian ∞ U univ →
    (∃ Q : Set Space, IsCompact Q ∧ ∀ x ∉ Q, U x = 0) →
    eLpNorm (fun x => (D.riemannian (D.time W r)).tensorNorm (U x)) 6 (D.μ (D.time W r)) ≤
      ENNReal.ofReal K * eLpNorm (fun x => (D.riemannian (D.time W r)).tensorNorm
        (covariantDerivative cartesian (D.riemannian (D.time W r)).toSmoothMetric U x)) 2
          (D.μ (D.time W r))

section Flat

variable {h : BilinearField S₃ Space} (hh : IsRiemannian S₃ h)

theorem evaluate_one {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (F : Tensor V 0 1) (u : Fin 0 → Dual ℝ V) (w : Fin 1 → V) :
    Tensor.evaluate u w F = oneFormEquiv V F (w 0) := by
  induction F using Tensor.induction (finBasis ℝ V) with
  | zero => simp
  | add a c ha hc => simp only [map_add, LinearMap.add_apply, ha, hc]
  | smul t a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | elem v a => simp

/-- A covector field as a tensor field with one covector slot. -/
def covectorField (U : Space → Space →L[ℝ] ℝ) : Tensor.Field Space Space 0 1 := fun x =>
  (oneFormEquiv (TangentSpace S₃ x)).symm (U x).toLinearMap

theorem covectorField_apply (U : Space → Space →L[ℝ] ℝ) (x v : Space) :
    oneFormEquiv (TangentSpace S₃ x) (covectorField U x) v = U x v := by
  rw [covectorField,LinearEquiv.apply_symm_apply]
  rfl

theorem covectorField_regular {U : Space → Space →L[ℝ] ℝ} (hU : ContDiff ℝ ∞ U) :
    RegularOn cartesian ∞ (covectorField U) univ := by
  intro χ hχ I J
  have hs : ContDiffOn ℝ ∞ χ.symm χ.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
  have hd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ χ.symm y (cartesian (J 0))) χ.target :=
    (hs.fderiv_of_isOpen χ.open_target (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hc : ContDiffOn ℝ ∞ (fun y => U (χ.symm y) (fderiv ℝ χ.symm y (cartesian (J 0))))
      χ.target := (hU.comp_contDiffOn hs).clm_apply hd
  refine (hc.mono inter_subset_left).congr fun y _ => ?_
  haveI : FiniteDimensional ℝ (TangentSpace S₃ (χ.symm y)) := inferInstanceAs
    (FiniteDimensional ℝ Space)
  rw [Tensor.inChart,evaluate_one]
  refine (covectorField_apply U (χ.symm y) _).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

include hh in
theorem flat_positive (x : Space) :
    Restart.Completed.Positive (CoordinateDensity.form (d := 3) h x) :=
  ⟨fun u v => hh.symm x u v,fun v hv => hh.positive x v hv⟩

/-- The metric length of a covector field is its Cartesian expression. -/
theorem covectorField_norm (U : Space → Space →L[ℝ] ℝ) (x : Space) :
    hh.tensorNorm (covectorField U x) =
      length (CoordinateDensity.form (d := 3) h x) (U x) := by
  obtain ⟨b,hb⟩ := (flat_positive hh x).exists_frame
  let b' : Basis (Fin 3) ℝ (TangentSpace S₃ x) := b
  have hb' : Observer.OrthoFrame (h x).toBilinForm b' := hb
  have hn : 0 ≤ hh.tensorNorm (covectorField U x) := Real.sqrt_nonneg _
  rw [length,pair_frame hb,← Real.sqrt_sq hn,hh.covariant_square_ortho b' hb',
    ← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [Tensor.oneForm_component,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  exact congrArg (· ^ 2) (covectorField_apply U x (b a))

/-- The covariant derivative of a covector field in Cartesian components. -/
theorem covectorField_derivative {U : Space → Space →L[ℝ] ℝ} (hU : ContDiff ℝ ∞ U)
    (x v w : Space) : oneFormEquiv (TangentSpace S₃ x)
      (Tensor.covAt cartesian hh.toSmoothMetric (covectorField U) x v) w =
        covariant (CoordinateDensity.form (d := 3) h) U (fderiv ℝ U) x v w := by
  have hY : ContDiff ℝ ∞ fun _ : Space => w := contDiff_const
  have h₁ := Tensor.covAlong_oneForm (b := cartesian) hh.toSmoothMetric
    (fun _ => v : TangentField Space Space) (Y := (fun _ => w : TangentField Space Space))
    isOpen_univ (mem_univ x) (covectorField_regular hU)
      (fun p _ => (contMDiffAt_vectorSpace_iff_contDiffAt.mpr hY.contDiffAt).contMDiffWithinAt)
  refine h₁.trans ?_
  have h₂ : hh.toSmoothMetric.cov (fun _ => v) (fun _ => w) x =
      christoffel (CoordinateDensity.form (d := 3) h) x v w := by
    refine (ProductSlab.flat_derivative hh hY x v).trans ?_
    rw [fderiv_fun_const]
    exact zero_add _
  have h₃ : Curvature.act (fun _ => v) (fun q => oneFormEquiv (TangentSpace S₃ q)
      (covectorField U q) w) x = fderiv ℝ U x v w := by
    have he : (fun q : Space => oneFormEquiv (TangentSpace S₃ q) (covectorField U q) w) =
        fun q => U q w := funext fun q => covectorField_apply U q w
    rw [Curvature.act,he]
    refine (DFunLike.congr_fun mfderiv_eq_fderiv v).trans ?_
    rw [fderiv_clm_apply (hU.differentiable (by simp) x) (differentiableAt_const w)]
    simp only [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.comp_zero,zero_add]
    rfl
  rw [h₃,h₂,Restart.Completed.covariant_entry]
  exact congrArg (fderiv ℝ U x v w - ·) (covectorField_apply U x _)

/-- The metric length of the covariant derivative of a covector field. -/
theorem covectorField_derivative_norm {U : Space → Space →L[ℝ] ℝ} (hU : ContDiff ℝ ∞ U)
    (x : Space) :
    hh.tensorNorm (covariantDerivative cartesian hh.toSmoothMetric (covectorField U) x) =
      length₂ (CoordinateDensity.form (d := 3) h x)
        (covariant (CoordinateDensity.form (d := 3) h) U (fderiv ℝ U) x) := by
  obtain ⟨b,hb⟩ := (flat_positive hh x).exists_frame
  let b' : Basis (Fin 3) ℝ (TangentSpace S₃ x) := b
  have hb' : Observer.OrthoFrame (h x).toBilinForm b' := hb
  have hn : 0 ≤ hh.tensorNorm
    (covariantDerivative cartesian hh.toSmoothMetric (covectorField U) x) := Real.sqrt_nonneg _
  rw [length₂,pair₂_frame hb,← Real.sqrt_sq hn,hh.covariant_square_ortho b' hb',
    DivCurl.sum_tuples_succ]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [pair_frame hb,← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Tensor.insert_basis,Tensor.oneForm_component,real_inner_self_eq_norm_sq,
    Real.norm_eq_abs,sq_abs,Tensor.covariantDerivative_insert]
  exact congrArg (· ^ 2) (covectorField_derivative hh hU x (b a) (b c))

/-- The length of a scalar as a tensor of rank zero. -/
theorem scalar_norm (f : Space → ℝ) (x : Space) :
    hh.tensorNorm (Tensor.scalar Space f x) = |f x| := by
  rw [IsRiemannian.tensorNorm,Tensor.metricNorm_scalar,Tensor.scalar,
    LinearEquiv.apply_symm_apply]

/-- The covariant derivative of a scalar is its differential. -/
theorem scalar_derivative {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space) :
    covariantDerivative cartesian hh.toSmoothMetric (Tensor.scalar Space f) x =
      covectorField (fderiv ℝ f) x := by
  refine (oneFormEquiv (TangentSpace S₃ x)).injective (LinearMap.ext fun v => ?_)
  refine (Bochner.df_apply hh.toSmoothMetric hf.contMDiff cartesian v).trans ?_
  refine Eq.trans ?_ (covectorField_apply (fderiv ℝ f) x v).symm
  exact DFunLike.congr_fun mfderiv_eq_fderiv v

end Flat

variable {S : ℝ} {D : Framed S} {W : Window S} {K : ℝ}

/-- The tensor bound contains the conditions of a cut on real scalars and covectors. -/
theorem TensorSobolev.sobolev (hT : TensorSobolev D W K) : D.Sobolev W K where
  scalar r f hf hc := by
    have h := hT r 0 0 (Tensor.scalar Space f)
      (Tensor.smooth_scalar cartesian isOpen_univ hf.contMDiff.contMDiffOn)
      ⟨tsupport f,hc,fun x hx => by
        rw [Tensor.scalar,image_eq_zero_of_notMem_tsupport hx,map_zero]⟩
    have h₁ : (fun x => (D.riemannian (D.time W r)).tensorNorm (Tensor.scalar Space f x)) =
        fun x => ‖f x‖ := funext fun x => scalar_norm _ f x
    have h₂ : (fun x => (D.riemannian (D.time W r)).tensorNorm (covariantDerivative cartesian
        (D.riemannian (D.time W r)).toSmoothMetric (Tensor.scalar Space f) x)) =
          fun x => length (D.form W r x) (fderiv ℝ f x) := funext fun x => by
      rw [scalar_derivative (D.riemannian (D.time W r)) hf]
      exact covectorField_norm _ _ x
    rw [h₁,h₂,eLpNorm_norm] at h
    exact h
  covector r U hU hc := by
    have h := hT r 0 1 (covectorField U) (covectorField_regular hU)
      ⟨tsupport U,hc,fun x hx => by
        rw [covectorField,image_eq_zero_of_notMem_tsupport hx]
        exact map_zero _⟩
    have h₁ : (fun x => (D.riemannian (D.time W r)).tensorNorm (covectorField U x)) =
        fun x => length (D.form W r x) (U x) := funext fun x => covectorField_norm _ U x
    have h₂ : (fun x => (D.riemannian (D.time W r)).tensorNorm (covariantDerivative cartesian
        (D.riemannian (D.time W r)).toSmoothMetric (covectorField U) x)) =
          fun x => length₂ (D.form W r x) (covariant (D.form W r) U (fderiv ℝ U) x) :=
      funext fun x => covectorField_derivative_norm _ hU x
    rw [h₁,h₂] at h
    exact h

end Curvature.Strichartz.FixedFace
