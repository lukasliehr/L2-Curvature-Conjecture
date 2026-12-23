import Curvature.ProductSlab.Completed.OperatorLimit
import Curvature.ProductSlab.Completed.SecondCompare

/-!
# The bound of the second normal derivative

The last clause of `st:fd160-1:path-limit`. On every slice the operator `Δφ + a·dφ` is at most
`√3|∇²φ| + η|dφ|` by the trace inequality and `|a| ≤ KMε ≤ η`. The lapse and the length of the
interval are at most one, so the norm in `L²(dV)` is at most the supremum of the slice norms.
-/

open Filter MeasureTheory Module Set Metric TopologicalSpace
open scoped ContDiff Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Chart (Form)
open Optical.NormalizedPhase.Interval
open _root_.Curvature.Sobolev (axis Gradient)
open Restart.Completed (HomOne Graph leafVolume leafVolume_ac leafHessian length length₂ pair_frame
  differential sizeZ inv leafVolume_ac)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Frames

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {B : Form Space}
  {b : Basis (Fin 3) ℝ Space} (hb : Observer.OrthoFrame B.toBilinForm b)
include hb

/-- The trace inequality `|tr P| ≤ √3|P|`. -/
theorem norm_traceOf_le (P : Space →L[ℝ] Space →L[ℝ] F) :
    ‖traceOf B P‖ ≤ √3 * length₂ B P := by
  rw [traceOf,trace_bilinear hb,length₂_frame hb]
  have h₁ : ‖∑ a, P (b a) (b a)‖ ≤ ∑ a : Fin 3, 1 * ‖P (b a) (b a)‖ :=
    (norm_sum_le _ _).trans (by simp)
  refine h₁.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  refine mul_le_mul (Real.sqrt_le_sqrt (by simp)) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  exact Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun c => ‖P (b a) (b c)‖ ^ 2)
    (fun c _ => sq_nonneg _) (Finset.mem_univ a)

/-- The product of a real covector with a covector with values in F. -/
theorem norm_dotOf_le (α : Space →L[ℝ] ℝ) (U : Space →L[ℝ] F) :
    ‖dotOf B α U‖ ≤ √(∑ a, α (b a) ^ 2) * length B U := by
  have h : dotOf B α U = ∑ a, α (b a) • U (b a) := by
    refine Eq.trans ?_ (trace_bilinear hb (α.smulRight U))
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_smul _ _ _
  have hl : length B U = √(∑ a, ‖U (b a)‖ ^ 2) := by
    rw [length,pair_frame hb]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => real_inner_self_eq_norm_sq _)
  rw [h,hl]
  have h₁ : ‖∑ a, α (b a) • U (b a)‖ ≤ ∑ a, |α (b a)| * ‖U (b a)‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_smul _ _).le)
  refine h₁.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_))
  simp only [sq_abs]

end Frames

section Leaf

variable {S : ℝ} (D : Framed S) {W : Window S}

/-- The orthonormal basis of a leaf with the legs of the frame. -/
theorem Framed.leaf_basis {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    ∃ b : Basis (Fin 3) ℝ Space, Observer.OrthoFrame (D.leaf t x).toBilinForm b ∧
      ∀ i, b i = D.legAt i (t,x) := by
  let e (i : Fin 3) : Space := D.legAt i (t,x)
  have he (a c : Fin 3) : D.leaf t x (e a) (e c) = if a = c then 1 else 0 :=
    D.legAt_pair a c (z := (t,x)) ht
  have hi : LinearIndependent ℝ e := by
    refine linearIndependent_iff'.mpr fun s w hw a ha => ?_
    have h := congrArg (fun v => D.leaf t x v (e a)) hw
    simpa only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,he,smul_eq_mul,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq',ha,if_true,map_zero,_root_.zero_apply] using h
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simp)
  have hb (a) : b a = e a := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi _) a
  exact ⟨b,fun a c => by rw [hb,hb]; exact he a c,hb⟩

variable {D}

/-- The length of `d log n` on the window. -/
theorem logDiff_length (q : W.J × Space) {b : Basis (Fin 3) ℝ Space}
    (hb : ∀ i, b i = D.legAt i (incl q)) (hs : DifferentiableAt ℝ
      (fun y => D.lapseAt ((incl q).1,y)) (incl q).2) :
    √(∑ a, D.logDiff (incl q) (b a) ^ 2) = lapseLen (D.setting W) q := by
  rw [D.lapseLen_incl W q]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun p _ => congrArg (· ^ 2) ?_)
  have h := D.frameD_slice (f := D.lapseAt) (t := (incl q).1) (x := (incl q).2) hs p
  rw [hb,Framed.accAt]
  exact congrArg ((D.lapseAt (incl q))⁻¹ * ·) h.symm

end Leaf

section Bound

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} {θ : Ioc (0:ℝ) 1}
  (hc : CommonChart D W Λ K ε M η)
include hc

omit hc in
theorem leafLength_measurable (t : W.J) (u : HomOne) : AEStronglyMeasurable
    (fun x => length (D.leaf t x) (differential u x)) (leafVolume (D.leaf t)) := by
  obtain ⟨P,hP,he⟩ := (Lp.memLp u.gradient).1
  have h₁ := (length_borel (W := W) D.toFramed (P := fun q => P q.2)
    (hP.measurable.comp measurable_snd)).comp
      (measurable_const.prodMk measurable_id : Measurable fun x : Space => (t,x))
  have h₂ : (fun x => length (D.form W t x) (Restart.Completed.cov (P x))) =ᵐ[volume]
      fun x => length (D.leaf t x) (differential u x) := by
    filter_upwards [he] with x hx
    have hd : differential u x = Restart.Completed.cov (P x) := congrArg Restart.Completed.cov hx
    rw [hd,D.leaf_eq W t]
  exact AEStronglyMeasurable.congr h₁.aestronglyMeasurable (leafVolume_ac.ae_le h₂)

theorem CommonChart.length₂_measurable (t : W.J) (u : Graph θ) : AEStronglyMeasurable
    (fun x => length₂ (D.leaf t x) (leafHessian (D.leaf t) u x)) (leafVolume (D.leaf t)) :=
  ((hc.hessAt_measurable t u).norm.mono_ac leafVolume_ac).congr (.of_forall fun x =>
    Restart.Completed.norm_frameArr
      (fun a c => D.legAt_pair a c (z := ((t:ℝ),x)) (W.sub t.2)) _)

/-- On every slice the operator `Δφ + a·dφ` is at most `√3|∇²φ| + η|dφ|`. -/
theorem CommonChart.spatial_le (t : W.J) (u : Graph θ) (x : Space) :
    ‖D.spatialOf (t,x) ((Graph.position u).gradient x) (Graph.hessian u x)‖ ≤
      √3 * length₂ (D.leaf t x) (leafHessian (D.leaf t) u x) +
        η * length (D.leaf t x) (differential (Graph.position u) x) := by
  obtain ⟨b,hb,he⟩ := D.leaf_basis (W.sub t.2) x
  rw [Framed.spatialOf_graph]
  refine (norm_add_le _ _).trans (add_le_add (norm_traceOf_le hb _) ((norm_dotOf_le hb _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))))
  have hs : DifferentiableAt ℝ (fun y => D.lapseAt ((t:ℝ),y)) x :=
    (Restart.Completed.slice_smooth (f := fun t x => D.lapseAt (t,x)) (D.lapseAt_smooth W)
      t.2).differentiable (by simp) x
  refine (logDiff_length (t,x) he hs).le.trans ?_
  exact (hc.coefficients.slices.2 (t,x)).trans ((le_max_left _ _).trans hc.threshold)

/-- The bound `‖T²φ‖_{L²(dV)} ≤ ‖F‖_{L²(dV)} + √3 sup_t‖∇²φ(t)‖₂ + η sup_t‖dφ(t)‖₂`, where `T²φ` is
the operator `-F + Δφ + a·dφ` of the limit. -/
theorem CommonChart.time_bound {y : C(Icc W.a W.b, Graph θ)} {φ w F : ℝ × Space → ℂ}
    {g k : Fin 3 → ℝ × Space → ℂ} {H : Fin 3 → Fin 3 → ℝ × Space → ℂ}
    (e : GraphFields W.lt.le y φ w g k H) (hF : Measurable F) :
    (D.total W 2 fun q : W.J × Space => limitTime D.toFramed F g H (incl q)) ≤
      (D.total W 2 fun q : W.J × Space => F (incl q)) +
        ENNReal.ofReal √3 * (⨆ t : W.J, D.hessSize t (y t)) +
          ENNReal.ofReal η * ⨆ t : W.J, sizeZ (D.leaf t) (Graph.position (y t)) := by
  let G (z : ℝ × Space) : ℂ := D.spatialOf z (WithLp.toLp 2 fun i => g i z)
    (WithLp.toLp 2 fun i => WithLp.toLp 2 fun m => H i m z)
  have hi : Measurable (incl : W.J × Space → ℝ × Space) := (incl_measurable W).measurable
  have hG : Measurable fun q : W.J × Space => G (incl q) := by
    have h₁ : (fun q : W.J × Space => G (incl q)) = fun q =>
        ∑ i, ∑ m, inv (D.leaf (incl q).1 (incl q).2) i m • H i m (incl q) +
          ∑ c, D.spatialCoeff c (incl q) • g c (incl q) :=
      funext fun q => Framed.spatialOf_sum _ _ _
    rw [h₁]
    refine Measurable.add (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun m _ => ?_)
      (Finset.measurable_sum _ fun c _ => ?_)
    · exact (strip_continuous (hc.cut.inverse_continuous i m)).measurable.smul
        ((e.second i m).measurable.comp hi)
    · exact (strip_continuous (hc.cut.coeff_continuous c)).measurable.smul
        ((e.gradient c).measurable.comp hi)
  have h₁ : (D.total W 2 fun q : W.J × Space => limitTime D.toFramed F g H (incl q)) ≤
      (D.total W 2 fun q : W.J × Space => F (incl q)) +
        D.total W 2 fun q : W.J × Space => G (incl q) := by
    refine (eLpNorm_add_le (f := fun q : W.J × Space => -F (incl q)) (g := fun q => G (incl q))
      (hF.comp hi).neg.aestronglyMeasurable hG.aestronglyMeasurable one_le_two).trans_eq ?_
    exact congrArg (· + _) (eLpNorm_neg (fun q : W.J × Space => F (incl q)) 2 (D.vol W))
  rw [add_assoc]
  refine h₁.trans (add_le_add le_rfl ?_)
  refine (D.total_le_mixed W (fun q => (hc.cut.lapse q).2) hG.enorm two_ne_zero
    ENNReal.ofNat_ne_top).trans ?_
  refine (eLpNorm_mono_enorm_ae (g := fun _ => ENNReal.ofReal √3 *
    (⨆ t : W.J, D.hessSize t (y t)) + ENNReal.ofReal η *
      ⨆ t : W.J, sizeZ (D.leaf t) (Graph.position (y t))) ?_).trans
        (Framed.timeNorm_le D.le_one fun _ => le_rfl)
  have hs₁ : ∀ᵐ t : W.J ∂W.dt, ∀ i, (fun x => g i (t,x)) =ᵐ[volume]
      graphGradient W.lt.le y i t := ae_all_iff.mpr fun i => ae_window W (e.gradient i).slices
  have hs₂ : ∀ᵐ t : W.J ∂W.dt, ∀ i m, (fun x => H i m (t,x)) =ᵐ[volume]
      graphSecond W.lt.le y i m t :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun m => ae_window W (e.second i m).slices
  filter_upwards [hs₁,hs₂] with t k₁ k₂
  rw [enorm_eq_self,enorm_eq_self]
  have h₂ : (fun x => G (t,x)) =ᵐ[volume] fun x =>
      D.spatialOf (t,x) ((Graph.position (y t)).gradient x) (Graph.hessian (y t) x) := by
    filter_upwards [ae_all_iff.mpr k₁,ae_all_iff.mpr fun i => ae_all_iff.mpr (k₂ i)] with x e₁ e₂
    refine congrArg₂ (D.spatialOf ((t:ℝ),x)) (PiLp.ext fun i => ?_)
      (PiLp.ext fun i => PiLp.ext fun m => ?_)
    · refine (e₁ i).trans ?_
      rw [graphGradient,clamp_mem W.lt.le t.2]
      rfl
    · refine (e₂ i m).trans ?_
      rw [graphSecond,clamp_mem W.lt.le t.2]
      rfl
  have h₃ : AEStronglyMeasurable (fun x => √3 * length₂ (D.leaf t x)
      (leafHessian (D.leaf t) (y t) x)) (leafVolume (D.leaf t)) :=
    (hc.length₂_measurable t (y t)).const_mul _
  have h₄ : AEStronglyMeasurable (fun x => η * length (D.leaf t x)
      (differential (Graph.position (y t)) x)) (leafVolume (D.leaf t)) :=
    (leafLength_measurable t (Graph.position (y t))).const_mul _
  rw [Framed.norm,← D.volume_form W t,← D.leaf_eq W t]
  refine (eLpNorm_congr_ae (leafVolume_ac.ae_le h₂)).trans_le ?_
  have h₅ : eLpNorm (fun x => D.spatialOf ((t:ℝ),x) ((Graph.position (y t)).gradient x)
      (Graph.hessian (y t) x)) 2 (leafVolume (D.leaf t)) ≤
        eLpNorm ((fun x => √3 * length₂ (D.leaf t x) (leafHessian (D.leaf t) (y t) x)) +
          fun x => η * length (D.leaf t x) (differential (Graph.position (y t)) x)) 2
            (leafVolume (D.leaf t)) :=
    eLpNorm_mono_real fun x => hc.spatial_le t (y t) x
  refine h₅.trans ((eLpNorm_add_le h₃ h₄ one_le_two).trans (add_le_add ?_ ?_))
  · refine (eLpNorm_const_smul (√3) (fun x => length₂ (D.leaf t x)
      (leafHessian (D.leaf t) (y t) x)) 2 _).trans_le ?_
    rw [Real.enorm_of_nonneg (Real.sqrt_nonneg 3)]
    exact mul_le_mul_right (le_iSup (fun t : W.J => D.hessSize t (y t)) t) _
  · refine (eLpNorm_const_smul η (fun x => length (D.leaf t x)
      (differential (Graph.position (y t)) x)) 2 _).trans_le ?_
    rw [Real.enorm_of_nonneg hc.weight_nonneg]
    exact mul_le_mul_right (le_iSup (fun t : W.J => sizeZ (D.leaf t) (Graph.position (y t))) t) _

end Bound
end Curvature.ProductSlab
