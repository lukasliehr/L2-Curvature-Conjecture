import Curvature.Exterior.ProductFields
import Curvature.ProductSlab.Representatives
import Curvature.ReferenceLapse.NormalEquation

/-!
# Slice norms of the exterior fields of a normal product

For `st:fm094-1:prefix-input` and `st:fd180-3:prefix-record`. The slice volume of the Cartesian
fields is the Riemannian one. The metric gradient of a function has the length of its differential,
and the energy of the second form is its `H¹` norm on the leaf.
-/

open Filter Set Manifold IsManifold Module Matrix MeasureTheory
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Angular (Space)
open Einstein (point)
open Einstein.BottomConstraints (mem_domain)
open Exterior.GreenLapse (Metric)
open Green.LogLapse (K dK)
open Harmonic (volumeMeasure)
open Initial.Continuity (tensorLength derivativeLength)
open MetricWeights (Comparable)
open Parabolic.Graph (gradientLength)
open ReferenceLapse (tensorH1)
open ReferenceLapse.NormalEquation (second)
open Sobolev (ScalarEnergy HasWeakGradient classicalGradient)
open scoped Sobolev.Homogeneous

variable {S : ℝ} {pos : 0 < S} {D : NormalSlab (Time.Domain.closedInterval pos) Space Space}
    (e : ℕ → ℝ) {t : ℝ}

/-- The fields of one slice are smooth, with the caps included. -/
theorem cartesian_patch (hv : D.Vacuum) (ht : t ∈ Icc 0 S) : Einstein.ConstraintFields.Patch univ
    ((D.cartesian e).spatial t) ((D.cartesian e).k t) := by
  have d := D.cartesian_geometry e hv
  have hm : MapsTo (point t) univ (D.cartesian e).D := fun _ _ => mem_domain.mpr ⟨ht,mem_univ _⟩
  have hs : ContDiff ℝ ∞ (point t) :=
    Einstein.spacetime.contDiff.comp (contDiff_const.prodMk contDiff_id)
  exact ⟨isOpen_univ,fun i j => (Einstein.symmetric_entry d.spatial_smooth i j).comp
    hs.contDiffOn hm,fun i j => (d.second_entry i j).comp hs.contDiffOn hm,
    fun x _ => d.definite _ (hm (mem_univ x)),fun _ _ => (Einstein.symm _).smul _⟩

open scoped Matrix.Norms.Frobenius in
/-- A slice comparable to the Euclidean metric. -/
theorem cartesian_slice (hv : D.Vacuum) (ht : t ∈ Icc 0 S) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hc : Comparable (D.h t) Λ) : Metric Λ ((D.cartesian e).spatial t) where
  one := hΛ
  smooth := contDiffOn_univ.mp (cartesian_patch e hv ht).smooth_metric
  positive := D.spatial_definite e ht
  bounds := fun x v => by
    rw [D.cartesian_spatial e ht,Buffer.quadratic_coef]
    exact hc x v

variable (D) in
theorem cartesian_measure (ht : t ∈ Icc 0 S) :
    (D.cartesian e).μ t = volumeMeasure (D.riemannian t ht) :=
  (Initial.Continuity.volume_eq (D.riemannian t ht) (D.cartesian_form e ht)).symm

variable (D) in
theorem cartesian_gradient (ht : t ∈ Icc 0 S) (u : Space → ℝ) :
    gradientLength ((D.cartesian e).spatial t) u = (D.riemannian t ht).differentialNorm u :=
  (Initial.Continuity.differentialNorm_eq (D.riemannian t ht) (D.spatial_definite e ht)
    (D.cartesian_form e ht) u).symm

variable (D) in
theorem cartesian_logLength (ht : t ∈ Icc 0 S) : (D.cartesian e).logLength t =
    (D.riemannian t ht).differentialNorm fun x => Real.log (D.n (t,x)) := by
  refine (D.cartesian_gradient e ht _).trans (congrArg _ (funext fun x => ?_))
  exact congrArg Real.log (D.cartesian_lapse e t x)

theorem cartesian_tensor (hv : D.Vacuum) (ht : t ∈ Icc 0 S) (x : Space) :
    tensorLength ((D.cartesian e).spatial t) ((D.cartesian e).k t) x =
      K (D.riemannian t ht) (Tensor.ofFormField (second D t)) x :=
  (Initial.Continuity.tensorNorm_eq (D.riemannian t ht) (D.spatial_definite e ht x)
    (D.cartesian_form e ht x) (cartesian_second e hv ht x)).symm

theorem cartesian_derivative (hv : D.Vacuum) (ht : t ∈ Icc 0 S) (x : Space) :
    derivativeLength ((D.cartesian e).spatial t) ((D.cartesian e).k t) x =
      dK (D.riemannian t ht) (Tensor.ofFormField (second D t)) x := by
  have hs := RicciCoordinates.field_regular (cartesian_patch e hv ht).smooth_second
  exact (Initial.Continuity.derivativeNorm_eq (D.riemannian t ht) (D.spatial_definite e ht x)
    (D.cartesian_form e ht) (cartesian_second e hv ht)
      ((contDiffOn_univ.mp hs).differentiable (by simp) x)).symm

/-- The energy of the second form is its `H¹` norm on the leaf. -/
theorem cartesian_energy (hv : D.Vacuum) (ht : t ∈ Icc 0 S) : (D.cartesian e).energy t =
    tensorH1 (D.riemannian t ht) (Tensor.ofFormField (second D t)) := by
  rw [Exterior.Fields.energy,tensorH1,D.cartesian_measure e ht,
    show tensorLength _ _ = _ from funext (cartesian_tensor e hv ht),
    show derivativeLength _ _ = _ from funext (cartesian_derivative e hv ht)]

/-- A function representing an element of the energy space belongs to `L⁶` of a comparable leaf and
its gradient to `L²`. -/
theorem cartesian_mem (hv : D.Vacuum) (ht : t ∈ Icc 0 S) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hc : Comparable (D.h t) Λ) {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (u : ScalarEnergy)
    (hu : ScalarEnergy.value u =ᵐ[volume] f) : MemLp f 6 ((D.cartesian e).μ t) ∧
      MemLp (gradientLength ((D.cartesian e).spatial t) f) 2 ((D.cartesian e).μ t) := by
  have M := cartesian_slice e hv ht hΛ hc
  have hw : HasWeakGradient ⊤ f (classicalGradient f) :=
    ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,fun _ =>
      Sobolev.hasWeakDeriv_of_contDiffOn hf.contDiffOn _⟩
  have hg : ScalarEnergy.gradient u =ᵐ[volume] classicalGradient f := by
    have h := (ScalarEnergy.weak u).unique
      (ProductSlab.weak_congr hw hu.symm .rfl)
    simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using h
  have h₆ : MemLp f 6 volume := (Lp.memLp _).ae_eq hu
  have h₂ : MemLp (classicalGradient f) 2 volume := (Lp.memLp _).ae_eq hg
  have hμ : (D.cartesian e).μ t = volumeMeasure M.riemannian := M.volume_eq.symm
  rw [hμ,← M.length_eq]
  exact ⟨⟨hf.continuous.aestronglyMeasurable,((M.six_comparison f).1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₆.2)⟩,
      (M.riemannian.continuous_differentialNorm hf.contMDiff).aestronglyMeasurable,
        ((M.two_comparison f).1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₂.2)⟩

end Curvature.Optical.AngularGeometry.NormalSlab
