import Curvature.ProductSlab.Completed.WaveTraces
import Curvature.Strichartz.FixedFace.Sources

/-!
# Completed classes with smooth representatives

For `st:strichartz-energy-bridge:completed-wave:annular`. If the position of an element of `Ḣ¹` or
of `E_*` has a smooth representative on a slice, its gradient, its second derivatives and its
Hessian on the leaf are the classical ones. Hence the geometric sizes of a completed path whose
slices are those of a smooth function on the closed strip are the classical norms of this function.
The same holds for the norms of the source paths and for the derivatives on the faces.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.FixedFace

open Angular (Space)
open Atoms (arraySq)
open Optical.NormalizedPhase.Interval
open ProductSlab (Data Framed Window CommonChart Face stripTime SumForcing HomForcing openStrip
  stripDist WaveEquation LocalCurve energyPosition energyVelocity graphPosition graphVelocity
  ae_window herm gradLen axis_ext dx_slice)
open Restart.Completed (HomOne Square Energy Graph cov cov₂ cov_axis cov₂_axis differential
  leafHessian leafVolume leafVolume_ac length length₂ sizeZ sizeOne sizeTwo ofFunction)
open _root_.Curvature.Sobolev (Gradient axis hasWeakDeriv_of_contDiffOn)
open Wave (dx)
open Wave.Normal (strip part dx_smul dx_sum)

section Slices

variable {G : Space → ℂ} (hG : ContDiff ℝ ∞ G)
include hG

/-- The differential of a class with a smooth representative is the classical one. -/
theorem smooth_differential {u : HomOne} (hu : (u.value : Space → ℂ) =ᵐ[volume] G) :
    differential u =ᵐ[volume] fderiv ℝ G := by
  have h (j : Fin 3) : (fun x => u.gradient x j) =ᵐ[volume] fun x => fderiv ℝ G x (axis j) := by
    have h₁ := (u.weak.2 j).congr (ae_restrict_of_ae hu) EventuallyEq.rfl
    have h₂ := h₁.unique (hasWeakDeriv_of_contDiffOn (hG.of_le (by simp)).contDiffOn (axis j))
    rwa [Opens.coe_top,Measure.restrict_univ] at h₂
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact axis_ext fun j => (cov_axis _ j).trans (hx j)

/-- The second derivatives of an element of `E_*` with a smooth position are the classical
ones. -/
theorem smooth_second {θ : Ioc (0:ℝ) 1} {u : Graph θ}
    (hu : ((Graph.position u).value : Space → ℂ) =ᵐ[volume] G) :
    ∀ᵐ x, cov₂ (Graph.hessian u x) = fderiv ℝ (fderiv ℝ G) x := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (m := ∞) (by simp)
  have h₀ := smooth_differential hG hu
  have h (i j : Fin 3) : (fun x => Graph.hessian u x i j) =ᵐ[volume]
      fun x => fderiv ℝ (fun y => fderiv ℝ G y (axis j)) x (axis i) := by
    have e : (fun x => (Graph.position u).gradient x j) =ᵐ[volume]
        fun x => fderiv ℝ G x (axis j) := by
      filter_upwards [h₀] with x hx
      rw [← hx]
      exact (cov_axis _ j).symm
    have h₁ := (Graph.isHessian u i j).congr (ae_restrict_of_ae e) EventuallyEq.rfl
    have h₂ := h₁.unique (hasWeakDeriv_of_contDiffOn
      ((hd.clm_apply contDiff_const).of_le (by simp)).contDiffOn (axis i))
    rwa [Opens.coe_top,Measure.restrict_univ] at h₂
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx
  refine axis_ext fun i => axis_ext fun j => ?_
  rw [cov₂_axis,cov_axis,hx i j]
  exact congrArg (fun L : Space →L[ℝ] ℂ => L (axis i))
    ((ContinuousLinearMap.apply ℝ ℂ (axis j)).hasFDerivAt.comp x
      (hd.differentiable (by simp) x).hasFDerivAt).fderiv

theorem sizeZ_smooth (B : Space → Chart.Form Space) {u : HomOne}
    (hu : (u.value : Space → ℂ) =ᵐ[volume] G) :
    sizeZ B u = eLpNorm (fun x => length (B x) (fderiv ℝ G x)) 2 (leafVolume B) :=
  eLpNorm_congr_ae (leafVolume_ac.ae_le
    ((smooth_differential hG hu).mono fun x hx => congrArg (length (B x)) hx))

theorem leafHessian_smooth (B : Space → Chart.Form Space) {θ : Ioc (0:ℝ) 1} {u : Graph θ}
    (hu : ((Graph.position u).value : Space → ℂ) =ᵐ[volume] G) :
    leafHessian B u =ᵐ[volume] Restart.Completed.Background.hessian B G := by
  filter_upwards [smooth_differential hG hu,smooth_second hG hu] with x h₁ h₂
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change cov₂ (Graph.hessian u x) v w - differential (Graph.position u) x _ = _
  rw [h₁,h₂]
  rfl

end Slices

section Window

variable {S : ℝ} {D : Data S} {W : Window S} {lam K : ℝ} {f : ℝ × Space → ℂ}
  (hf : ContDiffOn ℝ ∞ f (strip W.a W.b)) (t : W.J)
include hf

theorem gradNorm_class {u : HomOne} (hu : (u.value : Space → ℂ) =ᵐ[volume] fun x => f (t,x)) :
    D.gradNorm W (f ∘ incl : W.J × Space → ℂ) t = sizeZ (D.leaf t) u := by
  rw [sizeZ_smooth (Framed.strip_slice hf t) _ hu,Framed.gradNorm,Framed.norm_leaf]
  exact congrArg (fun F => eLpNorm F 2 _) (funext fun x => D.herm_grad hf t x)

theorem hessNorm_class {θ : Ioc (0:ℝ) 1} {u : Graph θ}
    (hu : ((Graph.position u).value : Space → ℂ) =ᵐ[volume] fun x => f (t,x)) :
    D.hessNorm W (f ∘ incl : W.J × Space → ℂ) t = D.hessSize t u := by
  rw [Framed.hessNorm,Framed.norm_leaf]
  refine eLpNorm_congr_ae (leafVolume_ac.ae_le ?_)
  filter_upwards [leafHessian_smooth (Framed.strip_slice hf t) (D.leaf t) hu] with x hx
  exact (D.herm_hess hf t x).trans (congrArg (length₂ (D.leaf t x)) hx.symm)

omit t in
/-- The product rule for iterated frame derivatives on the closed strip. -/
theorem second_smooth (p q : Fin 3) {z : ℝ × Space} (hz : z ∈ strip W.a W.b) :
    D.frameD p (D.frameD q f) z = ∑ b, D.frameD p (fun y => D.legAt q y b) z • dx f b z +
      ∑ a, ∑ b, (D.legAt p z a * D.legAt q z b) • dx (dx f b) a z := by
  have hp : z ∈ part W.a W.b univ := ⟨hz,mem_univ z⟩
  have hl (b : Fin 3) : DifferentiableOn ℝ (fun y => D.legAt q y b) (part W.a W.b univ) :=
    ((D.leg_component W q b).mono inter_subset_left).differentiableOn (by simp)
  have hd (b : Fin 3) : DifferentiableOn ℝ (dx f b) (part W.a W.b univ) :=
    ((Framed.strip_dx hf b).mono inter_subset_left).differentiableOn (by simp)
  have h₁ (a : Fin 3) : dx (D.frameD q f) a z = ∑ b, (D.legAt q z b • dx (dx f b) a z +
      dx (fun y => D.legAt q y b) a z • dx f b z) := by
    refine (dx_sum isOpen_univ hp Finset.univ (fun b _ => (hl b).smul (hd b)) a).trans ?_
    exact Finset.sum_congr rfl fun b _ => dx_smul isOpen_univ hp (hl b) (hd b) a
  rw [Framed.frameD]
  simp only [h₁,Finset.smul_sum,smul_add,smul_smul,Finset.sum_add_distrib,Framed.frameD,
    Finset.sum_smul,smul_eq_mul]
  rw [add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_comm.trans ?_) rfl
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => rfl

theorem slice_dx (x : Space) (i : Fin 3) :
    dx f i (t,x) = fderiv ℝ (fun y => f (t,y)) x (axis i) :=
  dx_slice ((Framed.strip_slice hf t).differentiable (by simp) x) i

/-- The array `(e_p(e_qu))` of an element of `E_*` with a smooth position. -/
theorem secondAt_class {θ : Ioc (0:ℝ) 1} {u : Graph θ}
    (hu : ((Graph.position u).value : Space → ℂ) =ᵐ[volume] fun x => f (t,x)) :
    D.secondAt t u =ᵐ[volume] fun x =>
      WithLp.toLp 2 fun p => WithLp.toLp 2 fun q => D.frameD p (D.frameD q f) (t,x) := by
  have hs := Framed.strip_slice hf t
  filter_upwards [smooth_differential hs hu,smooth_second hs hu] with x h₁ h₂
  have e₁ (b : Fin 3) : (Graph.position u).gradient x b = dx f b (t,x) := by
    rw [slice_dx hf t x b,← h₁]
    exact (cov_axis _ b).symm
  have e₂ (a b : Fin 3) : Graph.hessian u x a b = dx (dx f b) a (t,x) := by
    have h : Graph.hessian u x a b = fderiv ℝ (fderiv ℝ fun y => f (t,y)) x (axis a) (axis b) := by
      rw [← h₂,cov₂_axis,cov_axis]
    rw [h,slice_dx (Framed.strip_dx hf b) t x a,funext fun y => slice_dx hf t y b]
    have hd : DifferentiableAt ℝ (fderiv ℝ fun y => f (t,y)) x :=
      (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    exact (congrArg (fun L : Space →L[ℝ] ℂ => L (axis a))
      ((ContinuousLinearMap.apply ℝ ℂ (axis b)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv).symm
  refine PiLp.ext fun p => PiLp.ext fun q => ?_
  change ∑ b, _ • (Graph.position u).gradient x b + ∑ a, ∑ b, _ • Graph.hessian u x a b = _
  simp only [e₁,e₂]
  exact (second_smooth hf p q (z := (t,x)) ⟨t.2,mem_univ x⟩).symm

theorem secondNorm_class {θ : Ioc (0:ℝ) 1} {u : Graph θ}
    (hu : ((Graph.position u).value : Space → ℂ) =ᵐ[volume] fun x => f (t,x)) :
    D.secondNorm W (f ∘ incl : W.J × Space → ℂ) t = D.secondSize t u := by
  rw [Framed.secondNorm,Framed.norm_leaf,Framed.secondSize,← eLpNorm_norm (D.secondAt t u)]
  refine eLpNorm_congr_ae (leafVolume_ac.ae_le ?_)
  filter_upwards [secondAt_class (D := D) hf t hu] with x hx
  rw [hx,D.herm_second hf,PiLp.norm_eq_of_L2,Finset.sum_comm]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun p _ => ?_)
  rw [PiLp.norm_eq_of_L2,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rfl

variable (hc : D.Cut W lam K)
include hc

theorem normalNorm_class {w : Space → ℂ} (hw : w =ᵐ[volume] fun x => hc.normal.vel f (t,x)) :
    D.normalNorm W (f ∘ incl : W.J × Space → ℂ) t = eLpNorm w 2 (leafVolume (D.leaf t)) := by
  rw [eLpNorm_congr_ae (leafVolume_ac.ae_le hw),Framed.normalNorm,Framed.norm_leaf]
  exact (congrArg (fun F => eLpNorm F 2 _) (funext fun x => hc.herm_time hf (t,x))).trans
    (eLpNorm_norm _)

theorem gradTime_class {w : HomOne}
    (hw : (w.value : Space → ℂ) =ᵐ[volume] fun x => hc.normal.vel f (t,x)) :
    D.gradTimeNorm W (f ∘ incl : W.J × Space → ℂ) t = sizeZ (D.leaf t) w := by
  rw [sizeZ_smooth (Framed.strip_slice (hc.vel_smooth hf) t) _ hw,Framed.gradTimeNorm,
    Framed.norm_leaf]
  exact congrArg (fun F => eLpNorm F 2 _) (funext fun x => hc.herm_gradTime hf t x)

theorem sizeOne_class {u : Energy} (hu : (u.fst.value : Space → ℂ) =ᵐ[volume] fun x => f (t,x))
    (hw : (u.snd : Space → ℂ) =ᵐ[volume] fun x => hc.normal.vel f (t,x)) :
    D.gradNorm W (f ∘ incl : W.J × Space → ℂ) t +
      D.normalNorm W (f ∘ incl : W.J × Space → ℂ) t = sizeOne (D.leaf t) u :=
  congrArg₂ (· + ·) (gradNorm_class hf t hu) (normalNorm_class hf t hc hw)

theorem sizeTwo_class {θ : Ioc (0:ℝ) 1} {u : Graph θ}
    (hu : ((Graph.position u).value : Space → ℂ) =ᵐ[volume] fun x => f (t,x))
    (hw : ((Graph.velocity u).value : Space → ℂ) =ᵐ[volume] fun x => hc.normal.vel f (t,x)) :
    D.D₂ W (f ∘ incl : W.J × Space → ℂ) t = sizeTwo (D.leaf t) u :=
  congrArg₂ (· + ·) (hessNorm_class hf t hu) (gradTime_class hf t hc hw)

end Window
end Curvature.Strichartz.FixedFace
