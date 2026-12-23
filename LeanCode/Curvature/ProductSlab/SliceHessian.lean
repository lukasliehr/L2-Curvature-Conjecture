import Curvature.Connection.KEvolution.Hessian
import Curvature.ProductSlab.Cut

/-!
# The Hessian of a slice in Cartesian coordinates

For `st:fd156-1:hessian`. On the slice `{r} × ℝ³` the connection of the metric is the Euclidean
derivative plus the Christoffel symbols. Hence the array `e_i(e_j f) - ∑ r_i(l,j) e_l f` of a
smooth function f is the array of the covariant derivative of its differential, and the length
of the array is the metric length of this tensor. All lengths depend only on the restriction of
f to the slice.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms
open Chart (Form christoffel)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Optical.ReferenceCut
open Restart.Completed (covariant length length₂ pair_frame pair₂_frame)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

section Flat

theorem flat_chart (a p : Space) : chartD S₃ a p = ContinuousLinearMap.id ℝ Space := by
  rw [chartD,extChartAt_model_space_eq_id]
  exact mfderiv_id

variable {h : BilinearField S₃ Space} (hh : IsRiemannian S₃ h)
include hh

/-- The Cartesian components represent a metric on ℝ³. -/
theorem flat_metric (x : Space) :
    MetricRepresentative S₃ h x x (CoordinateDensity.form (d := 3) h) univ := by
  refine ⟨mem_extChartAt_source _,mem_univ _,CoordinateDensity.metric_on (d := 3) hh,
    fun y _ => ?_⟩
  ext u v
  rw [chartMetric_apply]
  simp only [flat_chart]
  rw [extChartAt_model_space_eq_id]
  have hi : (ContinuousLinearMap.id ℝ Space).inverse = .id ℝ Space :=
    ContinuousLinearMap.inverse_id
  exact (congrArg₂ (fun a b : Space => h y a b) (DFunLike.congr_fun hi u)
    (DFunLike.congr_fun hi v)).symm

omit hh in
theorem flat_vector {Y : Space → Space} (hY : ContDiff ℝ ∞ Y) (x a : Space) :
    VectorRepresentative S₃ Y a x Y univ := by
  refine ⟨isOpen_univ,mem_univ _,hY.contDiffOn,fun y _ => ?_⟩
  change _ = chartD S₃ a ((extChartAt S₃ a).symm y) (Y ((extChartAt S₃ a).symm y))
  rw [flat_chart,extChartAt_model_space_eq_id]
  rfl

/-- The covariant derivative of a vector field on ℝ³ in Cartesian components. -/
theorem flat_derivative {Y : Space → Space} (hY : ContDiff ℝ ∞ Y) (x v : Space) :
    hh.toSmoothMetric.vectorDerivative Y x v =
      fderiv ℝ Y x v + christoffel (CoordinateDensity.form (d := 3) h) x v (Y x) := by
  have H := hh.toSmoothMetric.vectorDerivative_eval (chartExtensions_of_smooth contMDiff_id)
    (fun p a _ => ⟨Y,univ,flat_vector hY p a⟩) (flat_metric hh x) (flat_vector hY x x) v
  simp only [flat_chart,extChartAt_model_space_eq_id] at H
  exact H

/-- The Hessian of a function on ℝ³ is the covariant derivative of its differential. -/
theorem flat_hessian {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x v w : Space) :
    Connection.hessian hh.toSmoothMetric f x v w =
      covariant (CoordinateDensity.form (d := 3) h) (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f)) x v w := by
  have hs : SmoothScalar S₃ f := fun p a _ => ⟨f,univ,isOpen_univ,mem_univ _,hf.contDiffOn,
    fun z _ _ => by rw [extChartAt_model_space_eq_id]; rfl⟩
  have hc : SmoothField S₃ (fun _ : Space => w) :=
    fun p a _ => ⟨fun _ => w,univ,flat_vector contDiff_const p a⟩
  have H := Connection.hessian_apply hh.toSmoothMetric hs hc x v
  have hd : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp)
  have h₁ : Connection.D S₃ (fun _ : Space => w) f = fun y => fderiv ℝ f y w :=
    funext fun y => DFunLike.congr_fun (mfderiv_eq_fderiv (f := f) (x := y)) w
  have h₂ : mvfderiv S₃ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fderiv ℝ f) x v w := by
    have h₃ : mvfderiv S₃ (fun y => fderiv ℝ f y w) x = fderiv ℝ (fun y => fderiv ℝ f y w) x :=
      mfderiv_eq_fderiv
    rw [h₃,(Chart.hasFDerivAt_eval (hd x).hasFDerivAt w).fderiv]
    rfl
  rw [h₁,h₂,flat_derivative hh contDiff_const] at H
  refine H.trans ?_
  rw [Restart.Completed.covariant_entry,fderiv_const_apply]
  have h₃ : mvfderiv S₃ f x = fderiv ℝ f x := mfderiv_eq_fderiv
  rw [h₃]
  exact congrArg (fun a : Space => fderiv ℝ (fderiv ℝ f) x v w - fderiv ℝ f x a)
    (zero_add (christoffel (CoordinateDensity.form (d := 3) h) x v w))

end Flat

/-- The slice `{r} × ℝ³` is a level of the clock. -/
theorem slice_level {J : Time.Domain} (r : J) :
    Connection.Level A S₃ (cutClock J) r.val (slice r : Space → J × Space) := by
  refine ⟨chartExtensions_of_smooth contMDiff_id,slice_embedding r,slice_smooth r,
    chartExtensions_of_smooth (slice_smooth r),slice_injective r,?_⟩
  ext q
  exact ⟨by rintro ⟨x,rfl⟩; rfl,fun hq => ⟨q.2,Prod.ext (Subtype.ext (Eq.symm hq)) rfl⟩⟩

/-- The restriction of a smooth function to a slice. -/
theorem slice_contDiff {J : Time.Domain} {f : J × Space → ℝ} (hf : SmoothScalar A f) (r : J) :
    ContDiff ℝ ∞ fun x => f (r,x) :=
  contMDiff_iff_contDiff.mp ((Coarea.scalar_contMDiff hf).comp (slice_smooth r))

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S) {f : W.J × Space → ℝ} (hf : SmoothScalar A f)
include hf

/-- The entries of the slice Hessian are the values of the covariant derivative of the
differential on the frame. -/
theorem spatialHessian_slice (r : W.J) (x : Space) (i j : Fin 3) :
    (D.setting W).spatialHessian f i j (r,x) =
      covariant (D.form W r) (fderiv ℝ fun y => f (r,y)) (fderiv ℝ (fderiv ℝ fun y => f (r,y))) x
        (D.leg W i (r,x)) (D.leg W j (r,x)) := by
  have L := slice_level (J := W.J) r
  have hl (i : Fin 3) : (D.setting W).leafE S₃ (slice r) i x = D.leg W i (r,x) :=
    slice_injective r x (((D.setting W).push_leafE L i x).trans
      ((D.frame_coordinate W i (r,x)).trans (slice_coordinate r x _).symm))
  have h := (D.setting W).spatialHessian_eq L hf i j x
  rw [hl,hl] at h
  refine h.trans ((flat_hessian ((D.setting W).spatial L) (slice_contDiff hf r) x _ _).trans ?_)
  have hm : CoordinateDensity.form (d := 3) (inducedField S₃ A (slice r) (D.metric W)) =
      D.form W r := congrArg (CoordinateDensity.form (d := 3)) (D.slice_metric W r)
  rw [hm]

/-- The length of the slice Hessian is the metric length of the covariant derivative of the
differential of the restriction. -/
theorem hessLen_slice (r : W.J) (x : Space) :
    hessLen (D.setting W) f (r,x) = length₂ (D.form W r x)
      (covariant (D.form W r) (fderiv ℝ fun y => f (r,y))
        (fderiv ℝ (fderiv ℝ fun y => f (r,y))) x) := by
  obtain ⟨b,hb,ho⟩ := D.exists_legs W (r,x)
  refine congrArg Real.sqrt ((Finset.sum_congr rfl fun i _ => ?_).trans (pair₂_frame ho _ _).symm)
  rw [pair_frame ho]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hb,hb,D.spatialHessian_slice W hf,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

/-- The second frame derivatives in terms of the restriction to the slice. -/
theorem d_d_slice (r : W.J) (x : Space) (i j : Fin 3) :
    (D.setting W).d (fun q => (D.setting W).d f q j) (r,x) i =
      fderiv ℝ (fun y => fderiv ℝ (fun z => f (r,z)) y (D.leg W j (r,y))) x (D.leg W i (r,x)) := by
  rw [D.d_slice W (smooth_d (D.setting W) hf j)]
  simp only [D.d_slice W hf]

omit hf in
/-- The slice lengths depend only on the restriction to the slice. -/
theorem lengths_congr {f h : W.J × Space → ℝ} (hf : SmoothScalar A f) (hh : SmoothScalar A h)
    (r : W.J) (he : ∀ x, f (r,x) = h (r,x)) (x : Space) :
    gradLen (D.setting W) f (r,x) = gradLen (D.setting W) h (r,x) ∧
      secondLen (D.setting W) f (r,x) = secondLen (D.setting W) h (r,x) ∧
      hessLen (D.setting W) f (r,x) = hessLen (D.setting W) h (r,x) := by
  have h' : (fun y => f (r,y)) = fun y => h (r,y) := funext he
  refine ⟨?_,?_,?_⟩
  · rw [D.gradLen_slice W hf,D.gradLen_slice W hh,h']
  · simp only [secondLen,arraySq,D.d_d_slice W hf,D.d_d_slice W hh,h']
  · rw [D.hessLen_slice W hf,D.hessLen_slice W hh,h']

end Framed
end Curvature.ProductSlab
