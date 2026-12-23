import Curvature.ProductSlab.Completed.CapGraph.Space
import Curvature.ProductSlab.Completed.PathValues
import Curvature.ProductSlab.Completed.VolumeForcing
import Curvature.ProductSlab.Impulse.CapInverse
import Curvature.ProductSlab.Impulse.CutIntegral
import Curvature.ProductSlab.Impulse.SourceWindow

/-!
# The cap norms and the source norm as seminorms

For Definition `st:fm161-3:cap-data`. On the slices of a common chart
`‖(v,w)‖_{*,t} = ‖∇²v‖_{2,t} + ‖dw‖_{2,t} + η‖dv‖_{2,t}` is a seminorm on the completed graph space
which is equivalent to its norm uniformly in t. The norm `‖dF‖_{L²(dV)}` is a seminorm on
`L²(I;Ḣ¹)`, equivalent to the Bochner norm and contracted by the cuts in time.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Chart (Form)
open _root_.Curvature.Sobolev (axis Gradient)
open Impulse (CapNorm mask masked masked_ae)
open Restart.Completed

section Slice

variable {g : Space → Form Space} {Λ L : ℝ} {θ : Ioc (0:ℝ) 1}

theorem slice_pair_smul (B : Form Space) (c : ℂ) (U W : Space →L[ℝ] ℂ) :
    pair B (c • U) (c • W) = ‖c‖ ^ 2 * pair B U W := by
  simp only [pair,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,Complex.inner,Complex.inner,map_mul,
    show c * W (axis j) * ((starRingEnd ℂ) c * (starRingEnd ℂ) (U (axis i))) =
      (c * (starRingEnd ℂ) c) * (W (axis j) * (starRingEnd ℂ) (U (axis i))) by ring,
    Complex.mul_conj,Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq]
  ring

theorem slice_length_smul (B : Form Space) (c : ℂ) (U : Space →L[ℝ] ℂ) :
    length B (c • U) = ‖c‖ * length B U := by
  rw [length,length,slice_pair_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem slice_length₂_smul (B : Form Space) (c : ℂ) (A : Space →L[ℝ] Space →L[ℝ] ℂ) :
    length₂ B (c • A) = ‖c‖ * length₂ B A := by
  have h : pair₂ B (c • A) (c • A) = ‖c‖ ^ 2 * pair₂ B A A := by
    simp only [pair₂,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [smul_apply,smul_apply,slice_pair_smul]
    ring
  rw [length₂,length₂,h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem gradient_smul_ae (c : ℂ) (u : HomOne) :
    ((c • u).gradient : Space → Gradient 3 ℂ) =ᵐ[volume] fun x => c • u.gradient x := by
  rw [← gradientL_apply,map_smul]
  exact Lp.coeFn_smul _ _

theorem cov_smul (c : ℂ) (a : Gradient 3 ℂ) : (cov (c • a) : Space →L[ℝ] ℂ) = c • cov a := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [smul_apply,cov_apply,cov_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm (v i) c (a i)

theorem cov₂_smul (c : ℂ) (a : Gradient 3 (Gradient 3 ℂ)) :
    (cov₂ (c • a) : Space →L[ℝ] Space →L[ℝ] ℂ) = c • cov₂ a := by
  refine (arrE₂ 3 ℂ).injective ?_
  change arr₂ (cov₂ (c • a)) = arr₂ (c • cov₂ a)
  rw [arr₂_cov]
  conv_lhs => rw [← arr₂_cov a]
  rfl

/-- The Hessian on the slice is homogeneous for complex scalars. -/
theorem slice_hessian_smul (c : ℂ) (u : Graph θ) :
    leafHessian g (c • u) =ᵐ[volume] fun x => c • leafHessian g u x := by
  have h : (Graph.hessian (c • u) : Space → Gradient 3 (Gradient 3 ℂ)) =ᵐ[volume]
      fun x => c • Graph.hessian u x := by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  have h' := gradient_smul_ae c (Graph.position u)
  rw [← map_smul] at h'
  filter_upwards [h,h'] with x h₁ h₂
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change cov₂ (Graph.hessian (c • u) x) v w - cov ((Graph.position (c • u)).gradient x) _ =
    c • (cov₂ (Graph.hessian u x) v w - cov ((Graph.position u).gradient x) _)
  rw [h₁,h₂,cov₂_smul,cov_smul,smul_sub]
  rfl

theorem slice_sizeTwo_smul (c : ℂ) (u : Graph θ) : sizeTwo g (c • u) = ‖c‖ₑ * sizeTwo g u := by
  have h : eLpNorm (fun x => length₂ (g x) (leafHessian g (c • u) x)) 2 (leafVolume g) =
      ‖c‖ₑ * eLpNorm (fun x => length₂ (g x) (leafHessian g u x)) 2 (leafVolume g) := by
    have he := eLpNorm_const_smul ‖c‖ (fun x => length₂ (g x) (leafHessian g u x)) 2
      (leafVolume g)
    rw [enorm_norm] at he
    rw [← he]
    refine eLpNorm_congr_ae ?_
    filter_upwards [leafVolume_ac.ae_le (slice_hessian_smul (g := g) c u)] with x hx
    rw [hx,slice_length₂_smul]
    rfl
  rw [sizeTwo,sizeTwo,h,map_smul,slice_sizeZ_smul,mul_add]

/-- The norm `D_g + θZ` of the completed graph space on a slice as a seminorm. -/
def capNorm (h : ∃ Λ L, SliceMetric g Λ L) : Seminorm ℂ (Graph θ) :=
  Seminorm.of (capSize g) (fun x y => by
    obtain ⟨Λ,L,hG⟩ := h
    have h₁ := slice_sizeTwo_triangle hG (x + y) x
    rw [add_sub_cancel_left] at h₁
    have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨slice_sizeTwo_top hG x,slice_sizeTwo_top hG y⟩) h₁
    rw [ENNReal.toReal_add (slice_sizeTwo_top hG x) (slice_sizeTwo_top hG y)] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (position_size ⟨Λ,L,hG⟩ 0 x y).2 θ.2.1.le
    rw [capSize,capSize,capSize]
    linarith) fun c x => by
    rw [capSize,capSize,slice_sizeTwo_smul,(position_size h c x 0).1,ENNReal.toReal_mul,
      toReal_enorm]
    ring

theorem capNorm_apply (h : ∃ Λ L, SliceMetric g Λ L) (y : Graph θ) :
    capNorm h y = capSize g y := rfl

/-- The cap norm in terms of the sizes with values in `[0,∞]`. -/
theorem capNorm_eq (hG : SliceMetric g Λ L) (y : Graph θ) :
    ENNReal.ofReal (capNorm ⟨Λ,L,hG⟩ y) =
      sizeTwo g y + ENNReal.ofReal θ * sizeZ g (Graph.position y) := by
  rw [capNorm_apply,capSize,ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg θ.2.1.le
    ENNReal.toReal_nonneg),ENNReal.ofReal_mul θ.2.1.le,
    ENNReal.ofReal_toReal (slice_sizeTwo_top hG y),ENNReal.ofReal_toReal (slice_sizeZ_top hG _)]

/-- The cap norm is equivalent to the norm of the graph space with a factor which depends only on Λ
and `L = ‖D_xg‖_{L³(dx)}`. -/
theorem capNorm_equiv (hG : SliceMetric g Λ L) :
    CapNorm (capNorm (θ := θ) ⟨Λ,L,hG⟩) (max 1 (graphConstant Λ * (1 + L))) := fun y => by
  obtain ⟨h₁,h₂⟩ := CapGraph.capSize_equiv hG y
  have hm : (0:ℝ) < max 1 (graphConstant Λ * (1 + L)) := zero_lt_one.trans_le (le_max_left _ _)
  constructor
  · rw [inv_mul_le_iff₀ hm]
    exact h₂.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (apply_nonneg (capNorm ⟨Λ,L,hG⟩) y))
  · exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y))

end Slice

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ}

theorem Framed.homSlice_smul (D : Framed S) (t : ℝ) (c : ℂ) (u : HomOne) :
    D.homSlice t (c • u) = ‖c‖ₑ ^ 2 * D.homSlice t u := by
  rw [Framed.homSlice,Framed.homSlice,← lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [leafVolume_ac.ae_le (gradient_smul_ae c u)] with x hx
  rw [hx,cov_smul,slice_length_smul,enorm_mul,enorm_norm]
  ring

theorem Framed.homNorm_smul (D : Framed S) (c : ℂ) (F : HomForcing W.a W.b) :
    D.homNorm W ((c • F : HomForcing W.a W.b) : ℝ → HomOne) = ‖c‖ₑ * D.homNorm W F := by
  refine Framed.sq_inj ?_
  rw [mul_pow,Framed.homNorm_sq,Framed.homNorm_sq,
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c F] with t ht
  rw [ht,Pi.smul_apply,D.homSlice_smul]

namespace CommonChart

variable (hc : CommonChart D W Λ K ε M η)

include hc in
theorem homNorm_top (F : HomForcing W.a W.b) : D.homNorm W F ≠ ⊤ :=
  ((hc.forcing_norms.2.1 F).1.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)).ne

/-- The norm `‖dF‖_{L²(dV)}` on `L²(I;Ḣ¹)` as a seminorm. -/
def srcNorm : Seminorm ℂ (HomForcing W.a W.b) :=
  Seminorm.of (fun F => (D.homNorm W F).toReal) (fun F G => by
    have h := (hom_triangle (D := D) (F + G) F).1
    rw [add_sub_cancel_left] at h
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hc.homNorm_top F,hc.homNorm_top G⟩) h
    rwa [ENNReal.toReal_add (hc.homNorm_top F) (hc.homNorm_top G)] at h') fun c F => by
    rw [D.homNorm_smul,ENNReal.toReal_mul,toReal_enorm]

theorem srcNorm_eq (F : HomForcing W.a W.b) : ENNReal.ofReal (hc.srcNorm F) = D.homNorm W F :=
  ENNReal.ofReal_toReal (hc.homNorm_top F)

/-- The factor between `‖dF‖_{L²(dV)}` and the Bochner norm depends only on Λ. -/
theorem srcNorm_equiv : 1 ≤ √2 * Λ ^ (5/4:ℝ) ∧ CapNorm hc.srcNorm (√2 * Λ ^ (5/4:ℝ)) := by
  have hΛ := hc.cut.one_le_lam
  have h₁ : 1 ≤ Λ ^ (5/4:ℝ) := Real.one_le_rpow hΛ (by norm_num)
  have h₂ : Λ ^ (5/4:ℝ) ≤ √2 * Λ ^ (5/4:ℝ) :=
    le_mul_of_one_le_left (zero_le_one.trans h₁) (Real.one_le_sqrt.mpr one_le_two)
  have hm : 0 < √2 * Λ ^ (5/4:ℝ) := zero_lt_one.trans_le (h₁.trans h₂)
  refine ⟨h₁.trans h₂,fun F => ?_⟩
  obtain ⟨a,b⟩ := hc.forcing_norms.2.1 F
  rw [← hc.srcNorm_eq F,← ofReal_norm F] at a b
  constructor
  · rw [inv_mul_le_iff₀ hm]
    rwa [← ENNReal.ofReal_mul hm.le,ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hm.le (apply_nonneg _ F))] at b
  · rw [← ENNReal.ofReal_mul (zero_le_one.trans h₁),ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (zero_le_one.trans h₁) (norm_nonneg F))] at a
    exact a.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg F))

/-- Multiplication by the indicator of `{t ≥ s}` contracts the source norm. -/
theorem srcNorm_cut (s : ℝ) (F : HomForcing W.a W.b) :
    hc.srcNorm (masked ℂ id s F) ≤ hc.srcNorm F := by
  refine ENNReal.toReal_mono (hc.homNorm_top F) ?_
  refine (ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp ?_
  rw [Framed.homNorm_sq,Framed.homNorm_sq]
  refine lintegral_mono_ae ?_
  filter_upwards [masked_ae (𝕜 := ℂ) (μ := stripTime W.a W.b) measurable_id s F] with t ht
  rw [ht,D.homSlice_smul]
  refine mul_le_of_le_one_left' ?_
  unfold mask
  split_ifs <;> simp

end CommonChart
end Curvature.ProductSlab
