import Curvature.ProductSlab.Completed.PathValues
import Curvature.ProductSlab.Completed.SecondCompare
import Curvature.ProductSlab.RadialCap.Paired

/-!
# Smooth representatives of the elements of `E_*`

For Theorem `st:a25-short-atoms:wave`. If the position and the velocity of an element of `E_*` have
smooth representatives on a slice, its first derivatives and its Hessian are the classical ones. No
support condition is used. The norms of `st:restart:completed-wave:evolution` on this slice are then
the norms of the classical derivatives. The sixth norm of the differential is bounded by the second
frame derivatives, by approximation with compact smooth pairs.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open _root_.Curvature.Sobolev (Gradient HasWeakDeriv axis hasWeakDeriv_of_contDiffOn)
open Restart.Completed (HomOne Graph cov cov_axis cov₂ cov₂_axis differential graphTest leafHessian
  leafVolume leafVolume_ac length length₂ sizeZ)
open Wave (dx)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {W : Window S} {θ : Ioc (0:ℝ) 1} {f : ℝ × Space → ℂ}

section Classical

variable (hf : ContDiffOn ℝ ∞ f (strip W.a W.b)) (t : W.J)
include hf

/-- A class in `Ḣ¹` with a smooth representative on a slice has its classical derivatives. -/
theorem slice_gradient {v : HomOne} (h : v.value =ᵐ[volume] fun x => f (t,x)) :
    (∀ᵐ x, differential v x = fderiv ℝ (fun y => f (t,y)) x) ∧
      ∀ᵐ x, ∀ i, v.gradient x i = dx f i (t,x) := by
  have hs : ContDiff ℝ ∞ fun y => f (t,y) := Framed.strip_slice hf t
  have h₁ := FixedPhase.differential_classical (hs.of_le (by simp)) h
  refine ⟨h₁,?_⟩
  filter_upwards [h₁] with x hx i
  rw [dx_slice (hs.differentiable (by simp) x) i,← hx,differential,cov_axis]

/-- The Hessian of an element of `E_*` with a smooth position on a slice is the classical one. -/
theorem slice_second {u : Graph θ} (h : (Graph.position u).value =ᵐ[volume] fun x => f (t,x)) :
    ∀ᵐ x, ∀ a b, Graph.hessian u x a b = dx (dx f b) a (t,x) := by
  have h₁ := (slice_gradient hf t h).2
  refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
  have hb : ContDiffOn ℝ ∞ (dx f b) (strip W.a W.b) := Framed.strip_dx hf b
  have hs : ContDiff ℝ ∞ fun y => dx f b (t,y) := Framed.strip_slice hb t
  have h₂ := (Graph.isHessian u a b).congr (f' := fun x => dx f b (t,x))
    (g' := fun x => Graph.hessian u x a b) (ae_restrict_of_ae (h₁.mono fun x hx => hx b))
      EventuallyEq.rfl
  have h₃ := hasWeakDeriv_of_contDiffOn (Ω := (⊤ : Opens Space)) (μ := volume)
    ((hs.of_le (m := 1) (by simp)).contDiffOn (s := ((⊤ : Opens Space) : Set Space))) (axis a)
  have h₄ := h₂.unique h₃
  rw [Opens.coe_top,Measure.restrict_univ] at h₄
  filter_upwards [h₄] with x hx
  exact hx.trans (dx_slice (hs.differentiable (by simp) x) a).symm

/-- The product rule for the second frame derivatives of a smooth function on the strip. -/
theorem second_expand (p q : Fin 3) {z : ℝ × Space} (hz : z ∈ strip W.a W.b) :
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
  exact congrArg₂ (· + ·) Finset.sum_comm rfl

variable {u : Graph θ} (hu : (Graph.position u).value =ᵐ[volume] fun x => f (t,x))
include hu

/-- The array `d²u` on the slice consists of the classical iterated frame derivatives. -/
theorem slice_array : D.secondAt t u =ᵐ[volume] fun x =>
    WithLp.toLp 2 fun p => WithLp.toLp 2 fun q => D.frameD p (D.frameD q f) (t,x) := by
  filter_upwards [(slice_gradient hf t hu).2,slice_second hf t hu] with x e₁ e₂
  refine PiLp.ext fun p => PiLp.ext fun q => ?_
  change ∑ b, _ • (Graph.position u).gradient x b + ∑ a, ∑ b, _ • Graph.hessian u x a b = _
  simp only [e₁,e₂]
  exact (second_expand hf p q (z := (t,x)) ⟨t.2,mem_univ x⟩).symm

/-- The covariant Hessian of the element is the classical one of its position. -/
theorem slice_hessian (G : Space → Chart.Form Space) : leafHessian G u =ᵐ[volume]
    Restart.Completed.Background.hessian G fun y => f (t,y) := by
  have hs : ContDiff ℝ ∞ fun y => f (t,y) := Framed.strip_slice hf t
  filter_upwards [(slice_gradient hf t hu).1,slice_second hf t hu] with x k₁ e₂
  have k₂ : cov₂ (Graph.hessian u x) = fderiv ℝ (fderiv ℝ fun y => f (t,y)) x := by
    refine axis_ext fun i => axis_ext fun j => ?_
    have hj : ContDiff ℝ ∞ fun y => dx f j (t,y) := Framed.strip_slice (Framed.strip_dx hf j) t
    have he : (fun y => dx f j (t,y)) = fun y => fderiv ℝ (fun y => f (t,y)) y (axis j) :=
      funext fun y => dx_slice (hs.differentiable (by simp) y) j
    rw [cov₂_axis,cov_axis,e₂,dx_slice (hj.differentiable (by simp) x) i,he]
    have hd : DifferentiableAt ℝ (fderiv ℝ fun y => f (t,y)) x :=
      (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    exact congrArg (fun L : Space →L[ℝ] ℂ => L (axis i))
      ((ContinuousLinearMap.apply ℝ ℂ (axis j)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun z => ?_
  change cov₂ (Graph.hessian u x) v z - differential (Graph.position u) x _ = _
  rw [k₁,k₂]
  rfl

/-- The norms `‖d²f‖₂`, `‖df‖₂` and `‖∇²f‖₂` on the slice. -/
theorem slice_sizes : D.secondNorm W (f ∘ incl : W.J × Space → ℂ) t = D.secondSize t u ∧
    D.gradNorm W (f ∘ incl : W.J × Space → ℂ) t = sizeZ (D.leaf t) (Graph.position u) ∧
    D.hessNorm W (f ∘ incl : W.J × Space → ℂ) t = D.hessSize t u := by
  refine ⟨?_,?_,?_⟩
  · rw [Framed.secondNorm,Framed.norm_leaf,Framed.secondSize,← eLpNorm_norm (D.secondAt t u)]
    refine eLpNorm_congr_ae (leafVolume_ac.ae_le ?_)
    filter_upwards [slice_array (D := D) hf t hu] with x hx
    rw [hx,D.herm_second hf,PiLp.norm_eq_of_L2,Finset.sum_comm]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun p _ => ?_)
    rw [PiLp.norm_eq_of_L2,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  · rw [Framed.gradNorm,Framed.norm_leaf]
    refine eLpNorm_congr_ae (leafVolume_ac.ae_le ?_)
    filter_upwards [(slice_gradient hf t hu).1] with x hx
    rw [D.herm_grad hf,hx]
  · rw [Framed.hessNorm,Framed.norm_leaf]
    refine eLpNorm_congr_ae (leafVolume_ac.ae_le ?_)
    filter_upwards [slice_hessian hf t hu (D.leaf t)] with x hx
    exact (D.herm_hess hf t x).trans (congrArg (length₂ (D.leaf t x)) hx.symm)

end Classical

section Six

theorem length_continuous (B : Chart.Form Space) :
    Continuous fun U : Space →L[ℝ] ℝ => length B U := by
  unfold length Restart.Completed.pair
  fun_prop

variable {Λ K ε M η : ℝ} (hc : CommonChart D W Λ K ε M η) (t : W.J) (u : Graph θ)
include hc

/-- The norm of the array is continuous on `E_*`. -/
theorem CommonChart.second_limit {v : ℕ → Graph θ} (h : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun k => D.secondSize t (v k)) atTop (𝓝 (D.secondSize t u)) := by
  refine point_limit (c := 2 * graphSize D W Λ) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    graphSize_ne_top) (second_triangle t) (fun u => ?_) h
  rw [mul_assoc]
  exact (hc.second_le t u).trans (mul_le_mul_right (hc.hessSize_le t u) 2)

/-- The sixth norm of the differential of a real position is bounded by its second frame
derivatives. -/
theorem CommonChart.gradient_six {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hu : (Graph.position u).value =ᵐ[volume] fun x => (φ x : ℂ)) :
    eLpNorm (fun x => length (D.leaf t x) (fderiv ℝ φ x)) 6 (leafVolume (D.leaf t)) ≤
      ENNReal.ofReal K * D.secondSize t u := by
  obtain ⟨z,hz,ha⟩ := test_sequence u
  let r (k : ℕ) (x : Space) : ℝ := ((z k).1 x).re
  have hr (k : ℕ) : ContDiff ℝ ∞ (r k) := Complex.reCLM.contDiff.comp (z k).1.contDiff
  have hk (k : ℕ) : HasCompactSupport (r k) :=
    (z k).1.hasCompactSupport.comp_left (g := Complex.re) rfl
  have hl (q : W.J × Space) : D.form W q.1 = D.leaf q.1 := (D.leaf_eq W q.1).symm
  have h₁ (k : ℕ) : eLpNorm (fun x => length (D.leaf t x) (fderiv ℝ (r k) x)) 6
      (leafVolume (D.leaf t)) ≤ ENNReal.ofReal K * D.secondSize t (graphTest θ (z k)) := by
    have h := constField W (z k).1
    have hs : SmoothScalar A fun q : W.J × Space => r k q.2 := h.tests.1.smooth
    have k₁ := hc.sobolev.gradient_second hs (r := t) ((hk k).fderiv (𝕜 := ℝ))
    have k₂ := secondNorm_path (D := D.toFramed) (θ := θ) h (constField W (z k).2) t
    rw [constField_graph] at k₂
    rw [← k₂]
    refine le_trans (le_of_eq ?_) (k₁.trans (mul_le_mul_right (eLpNorm_mono_real fun x => ?_) _))
    · rw [Framed.norm,← D.volume_form W t,hl (t,0)]
      refine congrArg (fun F => eLpNorm F 6 _) (funext fun x => ?_)
      rw [D.gradLen_slice W hs,hl (t,x)]
    · refine (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le ?_
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : ∀ᵐ x ∂leafVolume (D.leaf t), Tendsto (fun k => length (D.leaf t x)
      (fderiv ℝ (r k) x)) atTop (𝓝 (length (D.leaf t x) (fderiv ℝ φ x))) := by
    refine leafVolume_ac.ae_le ?_
    have g₁ (k : ℕ) : ∀ᵐ x, differential (Graph.position (graphTest θ (z k))) x =
        fderiv ℝ (z k).1 x := by
      refine FixedPhase.differential_classical ((z k).1.contDiff.of_le (by simp)) ?_
      have h := (constField W (z k).1).position_value t
      rwa [← (constField W (z k).1).graph_position (constField W (z k).2) θ t,
        constField_graph] at h
    have g₂ := FixedPhase.differential_classical (f := fun x => (φ x : ℂ))
      ((Complex.ofRealCLM.contDiff.comp hφ).of_le (by simp)) hu
    filter_upwards [ae_all_iff.mpr g₁,g₂,ha] with x e₁ e₂ e₃
    have l₁ : Tendsto (fun k => fderiv ℝ (z k).1 x) atTop
        (𝓝 (fderiv ℝ (fun x => (φ x : ℂ)) x)) := by
      have h := ((cov (F := ℂ) (d := 3)).continuous.tendsto _).comp
        ((continuous_fst.tendsto _).comp e₃)
      rw [← e₂]
      exact h.congr fun k => e₁ k
    have hd : DifferentiableAt ℝ (fun x => (φ x : ℂ)) x :=
      (Complex.ofRealCLM.contDiff.comp hφ).differentiable (by simp) x
    have l₂ : Tendsto (fun k => fderiv ℝ (r k) x) atTop (𝓝 (fderiv ℝ φ x)) := by
      have h := ((Complex.reCLM.postcomp Space).continuous.tendsto _).comp l₁
      have hq : fderiv ℝ φ x = Complex.reCLM.comp (fderiv ℝ (fun x => (φ x : ℂ)) x) :=
        (fderiv_parts hd).1
      rw [hq]
      exact h.congr fun k => ((fderiv_parts ((z k).1.contDiff.differentiable (by simp) x)).1).symm
    exact ((length_continuous (D.leaf t x)).tendsto _).comp l₂
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k => ?_) _ h₂).trans
    ((liminf_le_liminf (.of_forall h₁)).trans ?_)
  · have h := constField W (z k).1
    have hs : SmoothScalar A fun q : W.J × Space => r k q.2 := h.tests.1.smooth
    have hm : Continuous fun x => gradLen (D.setting W) (fun q : W.J × Space => r k q.2) (t,x) :=
      (gradLen_continuous (D.setting W) hs).comp (continuous_const.prodMk continuous_id)
    refine (hm.congr fun x => ?_).aestronglyMeasurable
    rw [D.gradLen_slice W hs,hl (t,x)]
  · exact (ENNReal.Tendsto.const_mul (hc.second_limit t u hz)
      (.inr ENNReal.ofReal_ne_top)).liminf_eq.le

end Six

end Curvature.ProductSlab
