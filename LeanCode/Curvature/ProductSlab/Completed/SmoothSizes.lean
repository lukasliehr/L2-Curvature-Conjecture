import Curvature.ProductSlab.Completed.ComplexBridge
import Curvature.ProductSlab.Completed.SmoothPaths
import Curvature.ProductSlab.Completed.VolumeForcing

/-!
# Geometric sizes along the paths of smooth waves

For `st:fd160-1:path-limit`. For a strip field f with normal derivative `Tf` the slice norms of the
chart are the geometric sizes of its path in the completed spaces, and the forcing norms are the
geometric norms of the classes of its wave operator. The compact estimates are restated for paths.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (Test)
open Optical.NormalizedPhase.Interval
open Restart.Completed (HomOne Square Energy Graph length length₂ leafVolume leafVolume_ac sizeZ
  sizeOne sizeTwo leafHessian cov cov₂ cov_axis cov₂_axis apply_eq_sum testClass testSquare
  test_square testHessian secondArray secondArray_mem covariant differential)
open _root_.Curvature.Sobolev (axis classicalGradient)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} {f : ℝ × Space → ℂ}

/-- A linear map is determined by its values on the axes. -/
theorem axis_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L L' : Space →L[ℝ] F}
    (h : ∀ i, L (axis i) = L' (axis i)) : L = L' :=
  ContinuousLinearMap.ext fun v => by
    rw [apply_eq_sum L v,apply_eq_sum L' v]
    exact Finset.sum_congr rfl fun i _ => by rw [h i]

theorem StripField.tests (h : StripField W.a W.b f) : Tests A (f ∘ incl : W.J × Space → ℂ) :=
  let ⟨_,hR⟩ := h.support
  strip_tests h.smooth hR

/-- The slice norm in terms of the coordinate volume of the leaf. -/
theorem Framed.norm_leaf (D : Framed S) (W : Window S) (u : W.J × Space → ℝ) (t : W.J) :
    D.norm W 2 u t = eLpNorm (fun x => u (t,x)) 2 (leafVolume (D.leaf t)) := by
  rw [Framed.norm,D.leaf_eq W t,D.volume_form W t]

/-- The geometric size of the differential of a slice. -/
theorem StripField.sizeZ_eq {a b : ℝ} (h : StripField a b f) (G : Space → Chart.Form Space)
    (t : Icc a b) : sizeZ G (h.position t) =
      eLpNorm (fun x => length (G x) (fderiv ℝ (fun y => f (t,y)) x)) 2 (leafVolume G) :=
  (testElement_sizes (𝕜 := ℂ) (G := G) (h.slice t)).2

theorem StripField.square_size {a b : ℝ} (h : StripField a b f) (G : Space → Chart.Form Space)
    (t : Icc a b) : eLpNorm (h.square t) 2 (leafVolume G) =
      eLpNorm (fun x => f (t,x)) 2 (leafVolume G) :=
  eLpNorm_congr_ae (leafVolume_ac.ae_le (h.square_apply t))

/-- The leaf Hessian along the path in the second completion is the classical one. -/
theorem StripField.leafHessian_path {a b : ℝ} {w : ℝ × Space → ℂ} (h : StripField a b f)
    (h' : StripField a b w) (θ : Ioc (0:ℝ) 1) (G : Space → Chart.Form Space) (t : Icc a b) :
    leafHessian G (h.graph h' θ t) =ᵐ[volume]
      Restart.Completed.Background.hessian G fun y => f (t,y) := by
  have h₂ := (secondArray_mem (h.slice t)).coeFn_toLp
  have h₁ : ∀ᵐ x, ∀ i : Fin 3, (h.position t).gradient x i = Wave.dx f i (t,x) :=
    ae_all_iff.mpr fun i => h.position_gradient t i
  filter_upwards [h₁,h₂] with x e₁ e₂
  have k₁ : differential (Graph.position (h.graph h' θ t)) x = fderiv ℝ (fun y => f (t,y)) x := by
    rw [h.graph_position h' θ t]
    refine axis_ext fun i => ?_
    rw [differential,cov_axis,e₁]
    exact (h.fderiv_slice t x i).symm
  have k₂ : cov₂ (Graph.hessian (h.graph h' θ t) x) = fderiv ℝ (fderiv ℝ fun y => f (t,y)) x := by
    refine axis_ext fun i => axis_ext fun j => ?_
    rw [cov₂_axis,cov_axis]
    change (testHessian (h.slice t)) x i j = _
    rw [testHessian,e₂]
    have hd : DifferentiableAt ℝ (fderiv ℝ fun y => f (t,y)) x :=
      ((h.slice_smooth t.2).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    exact congrArg (fun L : Space →L[ℝ] ℂ => L (axis i))
      ((ContinuousLinearMap.apply ℝ ℂ (axis j)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun u => ?_
  change cov₂ (Graph.hessian (h.graph h' θ t) x) v u -
    differential (Graph.position (h.graph h' θ t)) x _ = _
  rw [k₁,k₂]
  rfl

section Chart

variable (hc : CommonChart D W Λ K ε M η) (h : StripField W.a W.b f) (t : W.J)

/-- The path in the first completion of a smooth field and its normal derivative. -/
def StripField.energyPath {a b : ℝ} (h : StripField a b f) (N : NormalMetric a b Λ) :
    C(Icc a b, Energy) := h.energy (h.vel N)

/-- The path in the second completion of a smooth field and its normal derivative. -/
def StripField.graphPath {a b : ℝ} (h : StripField a b f) (N : NormalMetric a b Λ)
    (θ : Ioc (0:ℝ) 1) : C(Icc a b, Graph θ) := h.graph (h.vel N) θ

include h

theorem gradNorm_path : D.gradNorm W (f ∘ incl : W.J × Space → ℂ) t =
    sizeZ (D.leaf t) (h.position t) := by
  rw [h.sizeZ_eq,Framed.gradNorm,Framed.norm_leaf]
  exact congrArg (fun F => eLpNorm F 2 _) (funext fun x => D.herm_grad h.smooth t x)

include hc

theorem normalNorm_path : D.normalNorm W (f ∘ incl : W.J × Space → ℂ) t =
    eLpNorm ((h.vel hc.cut.normal).square t) 2 (leafVolume (D.leaf t)) := by
  rw [StripField.square_size,Framed.normalNorm,Framed.norm_leaf]
  refine Eq.trans (congrArg (fun F => eLpNorm F 2 _)
    (funext fun x => hc.cut.herm_time h.smooth (t,x))) ?_
  exact eLpNorm_norm _

theorem energy_path : D.gradNorm W (f ∘ incl : W.J × Space → ℂ) t +
    D.normalNorm W (f ∘ incl : W.J × Space → ℂ) t =
      sizeOne (D.leaf t) (h.energyPath hc.cut.normal t) :=
  congrArg₂ (· + ·) (gradNorm_path h t) (normalNorm_path hc h t)

theorem gradTimeNorm_path : D.gradTimeNorm W (f ∘ incl : W.J × Space → ℂ) t =
    sizeZ (D.leaf t) ((h.vel hc.cut.normal).position t) := by
  rw [StripField.sizeZ_eq,Framed.gradTimeNorm,Framed.norm_leaf]
  exact congrArg (fun F => eLpNorm F 2 _) (funext fun x => hc.cut.herm_gradTime h.smooth t x)

theorem hessNorm_path (θ : Ioc (0:ℝ) 1) : D.hessNorm W (f ∘ incl : W.J × Space → ℂ) t =
    eLpNorm (fun x => length₂ (D.leaf t x)
      (leafHessian (D.leaf t) (h.graphPath hc.cut.normal θ t) x)) 2 (leafVolume (D.leaf t)) := by
  rw [Framed.hessNorm,Framed.norm_leaf]
  refine eLpNorm_congr_ae (leafVolume_ac.ae_le ?_)
  filter_upwards [h.leafHessian_path (h.vel hc.cut.normal) θ (D.leaf t) t] with x hx
  exact (D.herm_hess h.smooth t x).trans (congrArg (length₂ (D.leaf t x)) hx.symm)

theorem graph_path (θ : Ioc (0:ℝ) 1) : D.D₂ W (f ∘ incl : W.J × Space → ℂ) t =
    sizeTwo (D.leaf t) (h.graphPath hc.cut.normal θ t) :=
  congrArg₂ (· + ·) (hessNorm_path hc h t θ) (gradTimeNorm_path hc h t)

theorem sum_path {F : ℝ → Square ℂ} (hF : ∀ᵐ t ∂stripTime W.a W.b,
    (fun x => hc.cut.normal.wave f (t,x)) =ᵐ[volume] F t) :
    D.sourceMixed W (f ∘ incl : W.J × Space → ℂ) = D.sumNorm W F := by
  refine source_norm ?_
  filter_upwards [hF] with t ht hm
  refine EventuallyEq.trans (.of_forall fun x => ?_) ht
  exact hc.cut.complexBox_incl h.smooth (⟨t,hm⟩,x)

end Chart

/-- The norm `∫‖dF(t)‖_{L²(dμ_t)}dt` of a source with values in `Ḣ¹`. -/
def Framed.homTime (D : Framed S) (W : Window S) (F : ℝ → HomOne) : ℝ≥0∞ :=
  ∫⁻ t in Icc W.a W.b, sizeZ (D.leaf t) (F t)

theorem hom_path (hc : CommonChart D W Λ K ε M η) (h : StripField W.a W.b f) {F : ℝ → HomOne}
    (hF : ∀ᵐ t ∂stripTime W.a W.b, (fun x => hc.cut.normal.wave f (t,x)) =ᵐ[volume] (F t).value) :
    D.JF W (f ∘ incl : W.J × Space → ℂ) = D.homNorm W F ∧
      D.BF W (f ∘ incl : W.J × Space → ℂ) = D.homTime W F := by
  set N := hc.cut.normal with hN
  have hw := h.wave N
  let u : W.J × Space → ℝ := herm (fun f => gradLen (D.setting W) ((D.setting W).box f))
    (f ∘ incl : W.J × Space → ℂ)
  have hu : Continuous u := (length_gradBox (D.setting W)).herm_continuous h.tests
  have hux (t : W.J) (x : Space) : u (t,x) = length (D.leaf t x)
      (fderiv ℝ (fun y => N.wave f (t,y)) x) := hc.cut.herm_gradBox h.smooth t x
  have he : ∀ᵐ t : W.J ∂W.dt, F t = hw.position t := by
    filter_upwards [ae_window W hF] with t ht
    refine Subtype.ext (Lp.ext (ht.symm.trans (hw.position_value t).symm) : (F t).value = _)
  have hs (t : W.J) : eLpNorm (fun x => u (t,x)) 2 (leafVolume (D.leaf t)) =
      sizeZ (D.leaf t) (hw.position t) := by
    rw [hw.sizeZ_eq]
    exact congrArg (fun F => eLpNorm F 2 _) (funext fun x => hux t x)
  constructor
  · refine Framed.sq_inj ?_
    rw [Framed.homNorm_sq,← W.lintegral_dt,Framed.JF,D.total_square W hu.measurable.enorm]
    refine lintegral_congr_ae ?_
    filter_upwards [he] with t ht
    rw [ht,Framed.homSlice,← D.volume_form W t,← D.leaf_eq W t]
    refine lintegral_congr_ae (leafVolume_ac.ae_le ?_)
    have h₁ : ∀ᵐ x, ∀ i : Fin 3, (hw.position t).gradient x i = Wave.dx (N.wave f) i (t,x) :=
      ae_all_iff.mpr fun i => hw.position_gradient t i
    filter_upwards [h₁] with x hx
    have k : cov ((hw.position t).gradient x) = fderiv ℝ (fun y => N.wave f (t,y)) x := by
      refine axis_ext fun i => ?_
      rw [cov_axis,hx]
      exact (hw.fderiv_slice t x i).symm
    rw [k,mul_comm,← D.lapseAt_eq W (t,x)]
    exact congrArg (fun v : ℝ => ENNReal.ofReal (D.lapseAt (t,x)) * ‖v‖ₑ ^ 2) (hux t x)
  · rw [Framed.homTime,← W.lintegral_dt,Framed.BF,Framed.mixed,Framed.timeNorm,
      eLpNorm_one_eq_lintegral_enorm]
    refine lintegral_congr_ae ?_
    filter_upwards [he] with t ht
    rw [ht,← hs t,← Framed.norm_leaf]
    rfl

end Curvature.ProductSlab
