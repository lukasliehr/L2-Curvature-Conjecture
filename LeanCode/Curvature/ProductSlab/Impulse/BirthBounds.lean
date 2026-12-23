import Curvature.ProductSlab.Impulse.ShortData
import Curvature.ProductSlab.Impulse.SourceMass
import Curvature.ProductSlab.Impulse.WindowImpulses

/-!
# Bounds for the spectral coefficients

For `st:fd161-2:spectral-impulses`. The cap norm of the pair `(0,v)` is the gradient norm of v on
the slice. With the weak product rule, Hölder's inequality and the Sobolev bound `C_S` at the cap
the coefficients satisfy `‖h_s(G)‖ ≤ C_iM_n‖dG(s)‖_{2,s}` at almost every birth, where
`C_i = 2C_I'C_U` and `M_n = 1 + C_SN`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open Chart (Form)
open Restart.Completed (HomOne Graph leafVolume leafVolume_ac length length₂ cov cov₂ sizeTwo sizeZ
  leafHessian differential covariant)

section Pairs

variable {η : Ioc (0:ℝ) 1} (B : Space → Form Space)

theorem gradient_zero : ((0 : HomOne).gradient : Space → Sobolev.Gradient 3 ℂ) =ᵐ[volume] 0 := by
  have h₀ : (0 : HomOne).gradient = 0 :=
    (Restart.Completed.gradientL_apply 0).symm.trans (map_zero Restart.Completed.gradientL)
  rw [h₀]
  exact Lp.coeFn_zero _ _ _

theorem sizeZ_zero : sizeZ B 0 = 0 := by
  refine (eLpNorm_congr_ae ?_).trans eLpNorm_zero
  filter_upwards [leafVolume_ac.ae_le gradient_zero] with x hx
  rw [differential,hx,Pi.zero_apply,map_zero]
  simp [Restart.Completed.length,Restart.Completed.pair]

theorem velocityPair_hessian (v : HomOne) : Graph.hessian (velocityPair η v) = 0 :=
  Graph.hessian_mk 0 v 0 .zero

theorem hessian_pair (v : HomOne) : leafHessian B (velocityPair η v) =ᵐ[volume] 0 := by
  have h : (Graph.hessian (velocityPair η v) : Space → _) =ᵐ[volume] 0 := by
    rw [velocityPair_hessian]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [h,gradient_zero] with x h₁ h₂
  rw [leafHessian,velocityPair_position,covariant,h₁,differential,h₂,Pi.zero_apply,Pi.zero_apply,
    map_zero,map_zero,map_zero,ContinuousLinearMap.zero_comp,sub_zero,Pi.zero_apply]

/-- The cap size of `(0,v)` is the gradient size of v. -/
theorem sizeTwo_pair (v : HomOne) : sizeTwo B (velocityPair η v) = gradientSize B v := by
  have h : eLpNorm (fun x => length₂ (B x) (leafHessian B (velocityPair η v) x)) 2
      (leafVolume B) = 0 := by
    refine (eLpNorm_congr_ae ?_).trans eLpNorm_zero
    filter_upwards [leafVolume_ac.ae_le (hessian_pair B v)] with x hx
    rw [hx]
    simp [length₂,Restart.Completed.pair₂,Restart.Completed.pair]
  rw [sizeTwo,h,zero_add,velocityPair_velocity]
  rfl

end Pairs

variable {S : ℝ} {D : ProductSlab.Data S} {Λ K ε M η N : ℝ}

/-- The chart restricted to a window. -/
theorem ShortChart.cut (h : ShortChart D Λ K ε M η N) (W : Window S) : D.Cut W Λ K :=
  h.chart.cut.restrict (show W.J.carrier ⊆ D.full.J.carrier from W.sub)

namespace ShortData

variable {h : ShortChart D Λ K ε M η N} {C_S Kb : ℝ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] (P : ShortData h C_S Kb X)

/-- The constant `C_i = 2C_I'C_U`. -/
def C_i : ℝ := 2 * P.impulse.C_I * P.impulse.C_U

/-- The constant `M_n = 1 + C_SN`. -/
def M_n (_ : ShortData h C_S Kb X) : ℝ := 1 + C_S * N

/-- The constant `C_c = √2 C_iM_n`. -/
def C_c : ℝ := √2 * P.C_i * P.M_n

/-- The number `q_I = C_cα√|I|`. -/
def q (W : Window S) : ℝ := P.C_c * P.alpha * √(W.b - W.a)

theorem C_i_nonneg : 0 ≤ P.C_i :=
  mul_nonneg (mul_nonneg zero_le_two P.impulse.C_I_nonneg) (zero_le_one.trans P.impulse.one_le_C_U)

theorem one_le_M_n : 1 ≤ P.M_n := le_add_of_nonneg_right (mul_nonneg P.sobolev_nonneg h.nonneg)

theorem C_c_nonneg : 0 ≤ P.C_c := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) P.C_i_nonneg)
  (zero_le_one.trans P.one_le_M_n)

/-- The inverses at the caps with the bound `C_i` from the cap norm. -/
theorem inverse_le (s : Icc (0:ℝ) S) (y : Graph (chartWeight η)) :
    ‖(P.impulse.A s).inverse y‖ ≤ P.C_i * P.impulse.cap s y := by
  rw [C_i,mul_assoc 2]
  exact P.impulse.inverse.2.1 s y

theorem window_length (W : Window S) : W.b - W.a ≤ S := by
  have h₁ := (W.sub (left_mem_Icc.mpr W.lt.le)).1
  have h₂ := (W.sub (right_mem_Icc.mpr W.lt.le)).2
  linarith

/-- The smallness `0 ≤ q_I ≤ 1/2` on every window. -/
theorem q_bounds (W : Window S) : 0 ≤ P.q W ∧ P.q W ≤ 1 / 2 := by
  have h₀ := mul_nonneg P.C_c_nonneg P.alpha_nonneg
  refine ⟨mul_nonneg h₀ (Real.sqrt_nonneg _),?_⟩
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (window_length W)) h₀).trans ?_
  refine le_trans (le_of_eq ?_) P.small
  rw [C_c,C_i,M_n,alpha]
  ring

/-- The cap norm of `(0,v)` is `‖dv‖_{2,t}`. -/
theorem cap_pair (t : Icc (0:ℝ) S) (v : HomOne) :
    ENNReal.ofReal (P.impulse.cap t (velocityPair (chartWeight η) v)) =
      gradientSize (D.leaf t) v := by
  rw [P.cap_eq,sizeTwo_pair,velocityPair_position,sizeZ_zero,mul_zero,add_zero]

/-- At almost every time the gradient of `n(t)w` is bounded by `M_n‖dw‖_{2,t}`. -/
theorem lapse_size : ∀ᵐ t ∂stripTime 0 S, ∀ w : HomOne,
    gradientSize (D.leaf t) (multiply ℂ ℂ (fun x => h.slab.n (t,x)) w) ≤
      ENNReal.ofReal P.M_n * gradientSize (D.leaf t) w := by
  have hs := ae_le_essSup (μ := volume.restrict (Icc (0:ℝ) S))
    (f := fun t => eLpNorm (fun x => h.slab.gradLength h.slab.n (t,x)) 3
      (leafVolume fun x => h.slab.leaf (t,x)))
  filter_upwards [hs,ae_restrict_mem measurableSet_Icc] with t ht hm w
  have hl : eLpNorm (fun x => length (D.leaf t x) (fderiv ℝ (fun y => h.slab.n (t,y)) x)) 3
      (leafVolume (D.leaf t)) ≤ ENNReal.ofReal N := by
    have he : (fun x => h.slab.leaf (t,x)) = D.leaf t := funext fun x => h.slab_leaf (t,x)
    have hd : (fun x => h.slab.gradLength h.slab.n (t,x)) =
        fun x => length (D.leaf t x) (fderiv ℝ (fun y => h.slab.n (t,y)) x) := by
      funext x
      rw [Wave.Normal.NormalMetric.gradLength,h.slab_leaf]
    have hN := ht.trans h.lapse
    rwa [he,hd] at hN
  have hG : Chart.IsMetricOn (D.leaf t) univ := by
    rw [D.leaf_apply D.full hm]
    exact D.form_metric D.full ⟨t,hm⟩
  refine (multiply_size (h.chart.cut.leafMetrics.elliptic t hm) hG
    (h.slab.lapse_mul.multiplier hm) w).trans ?_
  refine (add_le_add_right (mul_le_mul' hl (P.sobolev t hm w)) _).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul h.nonneg,M_n,ENNReal.ofReal_add zero_le_one
    (mul_nonneg P.sobolev_nonneg h.nonneg),ENNReal.ofReal_one,add_mul,one_mul,mul_comm N]

/-- The coefficient bound at almost every birth. -/
theorem birth_size (g : ℝ → HomOne) : ∀ᵐ s ∂stripTime 0 S, ‖P.impulse.birth g s‖ₑ ≤
    ENNReal.ofReal (P.C_i * P.M_n) * gradientSize (D.leaf s) (g s) := by
  filter_upwards [P.lapse_size,ae_restrict_mem measurableSet_Icc] with s hs hm
  rw [P.impulse.birth_of hm,Data.coefficient_apply,← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (P.inverse_le _ _)).trans ?_
  rw [ENNReal.ofReal_mul P.C_i_nonneg,map_neg,map_neg_eq_map,P.cap_pair,
    ENNReal.ofReal_mul P.C_i_nonneg,mul_assoc]
  exact mul_le_mul_right (hs (g s)) _

/-- The integral bound `∫_I‖h_s(G)‖ds ≤ C_iM_nB_G`. -/
theorem birth_integral (W : Window S) (g : ℝ → HomOne) :
    ∫⁻ s in Icc W.a W.b, ‖P.impulse.birth g s‖ₑ ≤
      ENNReal.ofReal (P.C_i * P.M_n) * sliceMass D.toFramed W g := by
  rw [sliceMass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae (ae_mono (time_mono W.sub) (P.birth_size g))

/-- The second integral bound `C_iM_nB_G ≤ C_c√|I|‖G‖`. -/
theorem mass_bound (W : Window S) (F : HomForcing W.a W.b) :
    ENNReal.ofReal (P.C_i * P.M_n) * sliceMass D.toFramed W F ≤
      ENNReal.ofReal (P.C_c * √(W.b - W.a)) * D.homNorm W F := by
  refine (mul_le_mul_right (sliceMass_le (h.cut W) (Lp.aestronglyMeasurable F)) _).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg P.C_i_nonneg
    (zero_le_one.trans P.one_le_M_n)),Real.sqrt_mul zero_le_two,C_c]
  congr 2
  ring

end ShortData

end Curvature.ProductSlab.Impulse
