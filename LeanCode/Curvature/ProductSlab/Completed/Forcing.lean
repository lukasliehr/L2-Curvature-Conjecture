import Curvature.ProductSlab.Completed.Chart
import Curvature.ProductSlab.Completed.Local
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The geometric forcing norms

Lemma `st:fd160-1:forcing-norms`. The inclusion of the strip `[a,b] × ℝ³` into `ℝ × ℝ³` preserves
`dt dx`. On every slice the volume density and the inverse metric are bounded above and below,
and `1/2 ≤ n ≤ 1`. Integration in time gives the equivalence of the geometric norms
`J₀(F) = ∫‖F(t)‖_{L²(dμ_t)}dt`, `J_*(F) = ‖dF‖_{L²(dV)}` and `‖F‖_{L²(dV)}` with the Bochner norms.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Chart (Form gram)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Restart.Completed (HomOne Square leafVolume leafVolume_ac length cov inv axes
  eLpNorm_leaf_le eLpNorm_le_leaf gradientL)
open _root_.Curvature.Sobolev (Gradient axis)
open _root_.Curvature.Sobolev.Homogeneous (DotH1)
open TransportCap (square_norm)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Strip

variable {S : ℝ} (W : Window S)

/-- The inclusion of the strip of a window is measure preserving for `dt dx`. -/
theorem incl_preserving : MeasurePreserving (incl : W.J × Space → ℝ × Space) (W.dt.prod volume)
    ((stripTime W.a W.b).prod volume) := by
  have h : MeasurePreserving (Subtype.val : W.J → ℝ) W.dt (stripTime W.a W.b) :=
    measurePreserving_subtype_coe measurableSet_Icc
  exact h.prod (.id volume)

theorem ae_window {P : ℝ → Prop} (h : ∀ᵐ t ∂stripTime W.a W.b, P t) : ∀ᵐ r ∂W.dt, P r.val :=
  (measurePreserving_subtype_coe measurableSet_Icc).quasiMeasurePreserving.ae h

theorem incl_measurable : MeasurableEmbedding (incl : W.J × Space → ℝ × Space) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap .id

variable {W} (D : Framed S)

theorem form_continuous : Continuous fun q : W.J × Space => D.form W q.1 q.2 := by
  have h := (D.leaf_smooth W).continuousOn.comp_continuous
    (f := (incl : W.J × Space → ℝ × Space)) incl_continuous fun q => incl_mem q
  refine h.congr fun q => ?_
  exact congrFun (D.leaf_eq W q.1) q.2

theorem inv_continuous (i j : Fin 3) :
    Continuous fun q : W.J × Space => inv (D.form W q.1 q.2) i j := by
  have hg : Continuous fun q : W.J × Space => gram (D.form W q.1 q.2) (axes 3) :=
    continuous_matrix fun i j => ((form_continuous D).clm_apply continuous_const).clm_apply
      continuous_const
  have hd (q : W.J × Space) : (gram (D.form W q.1 q.2) (axes 3)).det ≠ 0 := by
    have hB := D.form_positive W q.1 q.2
    refine (Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j =>
      hB.symm _ _) fun v hv => ?_).det_pos.ne'
    have hv' : (WithLp.toLp 2 v : Space) ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
    exact (hB.pos _ hv').trans_eq (gram_quadratic _ (WithLp.toLp 2 v)).symm
  have hi : Continuous fun q : W.J × Space => (gram (D.form W q.1 q.2) (axes 3))⁻¹ := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv']
    exact (hg.matrix_det.inv₀ hd).smul hg.matrix_adjugate
  exact hi.matrix_elem i j

/-- The length of a Borel field of covectors is Borel. -/
theorem length_borel {P : W.J × Space → Gradient 3 ℂ} (hP : Measurable P) :
    Measurable fun q : W.J × Space => length (D.form W q.1 q.2) (cov (P q)) := by
  have hc (i : Fin 3) : Measurable fun q => cov (P q) (axis i) := by
    simp only [Restart.Completed.cov_axis]
    exact (PiLp.continuous_apply 2 _ i).measurable.comp hP
  refine Real.continuous_sqrt.measurable.comp ?_
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  exact (inv_continuous D i j).measurable.mul (Measurable.inner (hc i) (hc j))

end Strip

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S)

/-- `J₀(F) = ∫_I ‖F(t)‖_{L²(dμ_t)} dt`. -/
def sumNorm (F : ℝ → Square ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Icc W.a W.b, eLpNorm (F t) 2 (leafVolume (D.leaf t))

/-- The integral `∫ n|du|² dμ_t` over a slice. -/
def homSlice (t : ℝ) (u : HomOne) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (D.lapseAt (t,x)) * ‖length (D.leaf t x) (cov (u.gradient x))‖ₑ ^ 2
    ∂leafVolume (D.leaf t)

/-- `J_*(F) = ‖dF‖_{L²(dV)}` for the measure `dV = n dt dμ_t`. -/
def homNorm (F : ℝ → HomOne) : ℝ≥0∞ :=
  (∫⁻ t in Icc W.a W.b, D.homSlice t (F t)) ^ (1/2:ℝ)

theorem root_sq (x : ℝ≥0∞) : (x ^ (1/2:ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

theorem homNorm_sq (F : ℝ → HomOne) :
    D.homNorm W F ^ 2 = ∫⁻ t in Icc W.a W.b, D.homSlice t (F t) := root_sq _

theorem sq_inj {x y : ℝ≥0∞} (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm ((ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp h.le)
    ((ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp h.ge)

/-- `J₀` is the mixed norm of every joint representative. -/
theorem sumNorm_eq {F : ℝ → Square ℂ} {f : ℝ × Space → ℂ}
    (hf : ∀ᵐ t ∂stripTime W.a W.b, (fun x => f (t,x)) =ᵐ[volume] F t) :
    D.sumNorm W F = D.mixed W 1 2 (f ∘ incl) := by
  rw [mixed,timeNorm,eLpNorm_one_eq_lintegral_enorm,sumNorm,← W.lintegral_dt]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_window W hf] with r hr
  rw [enorm_eq_self,norm,← D.volume_form W r,← D.leaf_eq W r]
  exact (eLpNorm_congr_ae (leafVolume_ac.ae_le hr)).symm

/-- `J_*` is the `L²(dV)` norm of the length of every joint gradient. -/
theorem homNorm_eq {F : ℝ → HomOne} {P : ℝ × Space → Gradient 3 ℂ}
    (hP : Joint W.a W.b (fun t => (F t).gradient) P) :
    D.homNorm W F = D.total W 2 fun q => length (D.form W q.1 q.2) (cov (P (incl q))) := by
  have hm : Measurable fun q : W.J × Space =>
      length (D.form W q.1 q.2) (cov (P (incl q))) :=
    length_borel D (hP.measurable.comp (incl_measurable W).measurable)
  refine sq_inj ?_
  rw [homNorm_sq,total,square_norm,D.lintegral_vol W (hm.enorm.pow_const 2),← W.lintegral_dt]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_window W hP.slices] with r hr
  rw [homSlice,← D.volume_form W r,← D.leaf_eq W r]
  refine lintegral_congr_ae ?_
  filter_upwards [leafVolume_ac.ae_le hr] with x hx
  have he : D.lapseAt (r.val,x) = D.n W (r,x) := D.lapseAt_eq W (r,x)
  rw [he,mul_comm,← hx]
  rfl

variable {D W} {lam K : ℝ} (hc : D.Cut W lam K)
include hc

theorem Cut.sum_bounds (F : ℝ → Square ℂ) :
    D.sumNorm W F ≤ ENNReal.ofReal (lam ^ (3/4:ℝ)) * eLpNorm F 1 (stripTime W.a W.b) ∧
      eLpNorm F 1 (stripTime W.a W.b) ≤ ENNReal.ofReal (lam ^ (3/4:ℝ)) * D.sumNorm W F := by
  have he : (3:ℝ) / (2 * (2:ℝ≥0∞).toReal) = 3/4 := by norm_num
  have hs (t : ℝ) (ht : t ∈ Icc W.a W.b) := hc.leafMetrics.elliptic t ht
  rw [eLpNorm_one_eq_lintegral_enorm,sumNorm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    have h := eLpNorm_leaf_le (hs t ht) (p := 2) (by norm_num) (F t)
    rwa [he,← Lp.enorm_def] at h
  · refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    have h := eLpNorm_le_leaf (hs t ht) (p := 2) (by norm_num) (F t)
    rwa [he,← Lp.enorm_def] at h

theorem Cut.lapse_bounds {t : ℝ} (ht : t ∈ Icc W.a W.b) (x : Space) :
    D.lapseAt (t,x) ∈ Icc (1/2:ℝ) 1 := by
  rw [D.lapseAt_apply W (z := (t,x)) ht]
  exact hc.lapse _

theorem Cut.slice_bounds {t : ℝ} (ht : t ∈ Icc W.a W.b) (u : HomOne) :
    D.homSlice t u ≤ gradientSize (D.leaf t) u ^ 2 ∧
      gradientSize (D.leaf t) u ^ 2 ≤ 2 * D.homSlice t u := by
  rw [gradientSize,square_norm,homSlice,← lintegral_const_mul' _ _ (by norm_num)]
  constructor <;> refine lintegral_mono fun x => ?_
  · exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (hc.lapse_bounds ht x).2)
  · dsimp only
    rw [← mul_assoc]
    refine le_mul_of_one_le_left' ?_
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.one_le_ofReal.mpr (by linarith [(hc.lapse_bounds ht x).1])

theorem Cut.hom_bounds (F : ℝ → HomOne) :
    D.homNorm W F ≤ ENNReal.ofReal (lam ^ (5/4:ℝ)) * eLpNorm F 2 (stripTime W.a W.b) ∧
      eLpNorm F 2 (stripTime W.a W.b) ≤
        ENNReal.ofReal (√2 * lam ^ (5/4:ℝ)) * D.homNorm W F := by
  have hs (t : ℝ) (ht : t ∈ Icc W.a W.b) := hc.leafMetrics.elliptic t ht
  constructor <;> refine (ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp ?_
  · rw [homNorm_sq,mul_pow,square_norm,
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => (hc.slice_bounds ht _).1.trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left' (gradientSize_equiv (hs t ht) (F t)).1 2
  · have h₂ : ENNReal.ofReal (√2 * lam ^ (5/4:ℝ)) ^ 2 =
        ENNReal.ofReal (lam ^ (5/4:ℝ)) ^ 2 * 2 := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt zero_le_two,ENNReal.ofReal_ofNat,mul_comm]
    rw [mul_pow,homNorm_sq,square_norm,h₂,mul_assoc,← lintegral_const_mul' _ _ (by norm_num),
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    refine le_trans ?_ (mul_le_mul_right (hc.slice_bounds ht _).2 _)
    rw [← mul_pow]
    exact pow_le_pow_left' (gradientSize_equiv (hs t ht) (F t)).2 2

end Framed
end Curvature.ProductSlab
