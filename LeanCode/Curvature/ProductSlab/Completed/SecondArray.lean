import Curvature.ProductSlab.Completed.PathSizes
import Curvature.ProductSlab.Completed.StripFrame

/-!
# The array of second frame derivatives in the second completion

For `st:fd160-1:path-limit`. The array `e_p(e_qu)` of an element u of `E_*` is defined on every
slice by the product rule from the coordinate derivatives. The comparison with the covariant Hessian
holds for compact smooth elements, whose fields are constant in time, and passes to all of `E_*` by
density. Hence the arrays of a converging sequence of paths converge uniformly in time.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open _root_.Curvature.Sobolev (axis Gradient)
open Restart.Completed (HomOne Square Energy Graph Hessians graphTest graph_dense leafVolume
  leafVolume_ac leafHessian frameArr norm_frameArr length₂ sizeTwo metricSlope graphConstant
  graph_equivalence gradientL)
open Wave (dx)
open Wave.Normal

variable {S : ℝ} (D : Framed S) {W : Window S} {θ : Ioc (0:ℝ) 1}

namespace Framed

/-- The array `(e_p(e_qu))` at a point from the coordinate derivatives of first and second order,
`e_p^a(∂_ae_q^b)∂_bu + e_p^ae_q^b∂_a∂_bu`. -/
def secondOf (z : ℝ × Space) (P : Gradient 3 ℂ) (H : Gradient 3 (Gradient 3 ℂ)) :
    Gradient 3 (Gradient 3 ℂ) :=
  WithLp.toLp 2 fun p => WithLp.toLp 2 fun q =>
    ∑ b, D.frameD p (fun y => D.legAt q y b) z • P b +
      ∑ a, ∑ b, (D.legAt p z a * D.legAt q z b) • H a b

/-- The array `(e_p(e_qu))` on the slice at time t for an element of `E_*`. -/
def secondAt (t : ℝ) (u : Graph θ) (x : Space) : Gradient 3 (Gradient 3 ℂ) :=
  D.secondOf (t,x) ((Graph.position u).gradient x) (Graph.hessian u x)

/-- The norm `‖d²u‖_{L²(dμ_t)}`. -/
def secondSize (t : ℝ) (u : Graph θ) : ℝ≥0∞ := eLpNorm (D.secondAt t u) 2 (leafVolume (D.leaf t))

/-- The norm `‖∇²u‖_{L²(dμ_t)}`. -/
def hessSize (t : ℝ) (u : Graph θ) : ℝ≥0∞ :=
  eLpNorm (fun x => length₂ (D.leaf t x) (leafHessian (D.leaf t) u x)) 2 (leafVolume (D.leaf t))

/-- The covariant Hessian in the frame of the leaves. -/
def hessAt (t : ℝ) (u : Graph θ) (x : Space) : Gradient 3 (Gradient 3 ℂ) :=
  frameArr (fun i => D.legAt i (t,x)) (leafHessian (D.leaf t) u x)

variable {D}

theorem secondOf_sub (z : ℝ × Space) (P P' : Gradient 3 ℂ) (H H' : Gradient 3 (Gradient 3 ℂ)) :
    D.secondOf z (P - P') (H - H') = D.secondOf z P H - D.secondOf z P' H' := by
  refine PiLp.ext fun p => PiLp.ext fun q => ?_
  have h₁ (b : Fin 3) : (P - P') b = P b - P' b := rfl
  have h₂ (a b : Fin 3) : (H - H') a b = H a b - H' a b := rfl
  change ∑ b, _ • (P - P') b + ∑ a, ∑ b, _ • (H - H') a b =
    (∑ b, _ • P b + ∑ a, ∑ b, _ • H a b) - (∑ b, _ • P' b + ∑ a, ∑ b, _ • H' a b)
  simp only [h₁,h₂,smul_sub,Finset.sum_sub_distrib]
  exact (add_sub_add_comm _ _ _ _).symm

theorem secondOf_continuous (z : ℝ × Space) :
    Continuous fun u : Gradient 3 ℂ × Gradient 3 (Gradient 3 ℂ) => D.secondOf z u.1 u.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q => ?_))
  fun_prop

theorem secondAt_sub (t : ℝ) (u v : Graph θ) : D.secondAt t (u - v) =ᵐ[volume]
    fun x => D.secondAt t u x - D.secondAt t v x := by
  have h₁ := Restart.Completed.gradient_sub_ae (Graph.position u) (Graph.position v)
  have h₂ := Lp.coeFn_sub (Graph.hessian u) (Graph.hessian v)
  rw [← map_sub] at h₁ h₂
  filter_upwards [h₁,h₂] with x hx hy
  rw [secondAt,hx,hy]
  exact secondOf_sub _ _ _ _ _

theorem secondOf_joint {t : ℝ} (ht : t ∈ Icc W.a W.b) :
    Continuous fun z : Space × (Gradient 3 ℂ × Gradient 3 (Gradient 3 ℂ)) =>
      D.secondOf (t,z.1) z.2.1 z.2.2 := by
  have hs {c : ℝ × Space → ℝ} (hc : ContDiffOn ℝ ∞ c (strip W.a W.b)) :
      Continuous fun x : Space => c (t,x) :=
    hc.continuousOn.comp_continuous (by fun_prop) fun x => ⟨ht,mem_univ x⟩
  have h₁ (p q b : Fin 3) := (hs (frameD_smooth (D := D) (D.leg_component W q b) p)).comp
    (continuous_fst (X := Space) (Y := Gradient 3 ℂ × Gradient 3 (Gradient 3 ℂ)))
  have h₂ (p a : Fin 3) := (hs (D.leg_component W p a)).comp
    (continuous_fst (X := Space) (Y := Gradient 3 ℂ × Gradient 3 (Gradient 3 ℂ)))
  have h₃ (b : Fin 3) : Continuous fun P : Gradient 3 ℂ => P b := by fun_prop
  have h₄ (a b : Fin 3) : Continuous fun H : Gradient 3 (Gradient 3 ℂ) => H a b := by fun_prop
  have k₁ := continuous_fst.comp
    (continuous_snd (X := Space) (Y := Gradient 3 ℂ × Gradient 3 (Gradient 3 ℂ)))
  have k₂ := continuous_snd.comp
    (continuous_snd (X := Space) (Y := Gradient 3 ℂ × Gradient 3 (Gradient 3 ℂ)))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q => ?_))
  exact (continuous_finsetSum _ fun b _ => (h₁ p q b).smul ((h₃ b).comp k₁)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((h₂ p a).mul (h₂ q b)).smul ((h₄ a b).comp k₂))

theorem secondOf_measurable {t : ℝ} (ht : t ∈ Icc W.a W.b) {P : Space → Gradient 3 ℂ}
    {H : Space → Gradient 3 (Gradient 3 ℂ)} (hP : AEStronglyMeasurable P volume)
    (hH : AEStronglyMeasurable H volume) :
    AEStronglyMeasurable (fun x => D.secondOf (t,x) (P x) (H x)) volume := by
  have h₁ : AEStronglyMeasurable (fun x : Space => (x,(P x,H x))) volume :=
    aestronglyMeasurable_id.prodMk (hP.prodMk hH)
  have h₂ := Continuous.comp_aestronglyMeasurable
    (g := fun z : Space × (Gradient 3 ℂ × Gradient 3 (Gradient 3 ℂ)) =>
      D.secondOf (t,z.1) z.2.1 z.2.2) (secondOf_joint ht) h₁
  beta_reduce at h₂
  exact h₂

theorem secondAt_measurable {t : ℝ} (ht : t ∈ Icc W.a W.b) (u : Graph θ) :
    AEStronglyMeasurable (D.secondAt t u) volume :=
  secondOf_measurable ht (Lp.aestronglyMeasurable (gradientL (Graph.position u)))
    (Lp.aestronglyMeasurable (Graph.hessian u))

theorem hessSize_eq {t : ℝ} (ht : t ∈ Icc 0 S) (u : Graph θ) :
    D.hessSize t u = eLpNorm (D.hessAt t u) 2 (leafVolume (D.leaf t)) := by
  rw [hessSize,← eLpNorm_norm (D.hessAt t u)]
  refine congrArg (fun F => eLpNorm F 2 _) (funext fun x => (norm_frameArr (fun a c => ?_) _).symm)
  exact D.legAt_pair a c (z := (t,x)) ht

theorem hessAt_sub (t : ℝ) (u v : Graph θ) : D.hessAt t (u - v) =ᵐ[volume]
    fun x => D.hessAt t u x - D.hessAt t v x :=
  Restart.Completed.pathArray_sub (g := D.leaf) (e := fun t x i => D.legAt i (t,x)) t u v

end Framed

section Smooth

variable {D} {f w : ℝ × Space → ℂ} (h : StripField W.a W.b f) (h' : StripField W.a W.b w)
include h

theorem second_product (p q : Fin 3) {z : ℝ × Space} (hz : z ∈ strip W.a W.b) :
    D.frameD p (D.frameD q f) z = ∑ b, D.frameD p (fun y => D.legAt q y b) z • dx f b z +
      ∑ a, ∑ b, (D.legAt p z a * D.legAt q z b) • dx (dx f b) a z := by
  have hp : z ∈ part W.a W.b univ := ⟨hz,mem_univ z⟩
  have hl (b : Fin 3) : DifferentiableOn ℝ (fun y => D.legAt q y b) (part W.a W.b univ) :=
    ((D.leg_component W q b).mono inter_subset_left).differentiableOn (by simp)
  have hd (b : Fin 3) : DifferentiableOn ℝ (dx f b) (part W.a W.b univ) :=
    (h.dx b).differentiable_part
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

/-- For a smooth field the array is the array of the iterated frame derivatives. -/
theorem second_path (t : W.J) : D.secondAt t (h.graph h' θ t) =ᵐ[volume] fun x =>
    WithLp.toLp 2 fun p => WithLp.toLp 2 fun q => D.frameD p (D.frameD q f) (t,x) := by
  have h₁ : ∀ᵐ x, ∀ b : Fin 3, (h.position t).gradient x b = dx f b (t,x) :=
    ae_all_iff.mpr fun b => h.position_gradient t b
  have h₂ : ∀ᵐ x, ∀ a b : Fin 3, h.hessian t x a b = dx (dx f b) a (t,x) := by
    filter_upwards [(Restart.Completed.secondArray_mem (h.slice t)).coeFn_toLp] with x hx a b
    change (Restart.Completed.testHessian (h.slice t)) x a b = _
    rw [Restart.Completed.testHessian,hx]
    change fderiv ℝ (fun y => fderiv ℝ (h.slice t) y (axis b)) x (axis a) = _
    rw [funext fun y => h.fderiv_slice t y b]
    exact (h.dx b).fderiv_slice t x a
  filter_upwards [h₁,h₂] with x e₁ e₂
  refine PiLp.ext fun p => PiLp.ext fun q => ?_
  rw [Framed.secondAt,h.graph_position h' θ t,h.graph_hessian h' θ t]
  change ∑ b, _ • (h.position t).gradient x b + ∑ a, ∑ b, _ • h.hessian t x a b = _
  simp only [e₁,e₂]
  exact (second_product h p q (z := (t,x)) ⟨t.2,mem_univ x⟩).symm

theorem secondNorm_path (t : W.J) : D.secondNorm W (f ∘ incl : W.J × Space → ℂ) t =
    D.secondSize t (h.graph h' θ t) := by
  rw [Framed.secondNorm,Framed.norm_leaf,Framed.secondSize,
    ← eLpNorm_norm (D.secondAt t (h.graph h' θ t))]
  refine eLpNorm_congr_ae (leafVolume_ac.ae_le ?_)
  filter_upwards [second_path (D := D) h h' (θ := θ) t] with x hx
  rw [hx,D.herm_second h.smooth,PiLp.norm_eq_of_L2,Finset.sum_comm]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun p _ => ?_)
  rw [PiLp.norm_eq_of_L2,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rfl

theorem hessNorm_graph (t : W.J) : D.hessNorm W (f ∘ incl : W.J × Space → ℂ) t =
    D.hessSize t (h.graph h' θ t) := by
  rw [Framed.hessNorm,Framed.norm_leaf]
  refine eLpNorm_congr_ae (leafVolume_ac.ae_le ?_)
  filter_upwards [h.leafHessian_path h' θ (D.leaf t) t] with x hx
  exact (D.herm_hess h.smooth t x).trans (congrArg (length₂ (D.leaf t x)) hx.symm)

end Smooth
end Curvature.ProductSlab
