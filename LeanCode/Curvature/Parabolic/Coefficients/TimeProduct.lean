import Curvature.Parabolic.EnergySpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Order.ProjIcc

/-!
# Products of a continuous path and a square integrable field

For `sc:parabolic:geometric-reduction`, the coefficient path is
continuous on the closed interval. The lift and the product are
classes for Lebesgue measure restricted to the open interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Energy (μ Times Square)

variable {T : ℝ} {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

theorem ae_time (T : ℝ) : ∀ᵐ t ∂μ T, t ∈ Icc 0 T :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => Ioo_subset_Icc_self ht

theorem const_norm (hT : 0 < T) (v : E) :
    ‖Lp.const 2 (μ T) v‖ = √T * ‖v‖ := by
  rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num),measureReal_def,
    Energy.μ,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
    ENNReal.toReal_ofReal hT.le,ENNReal.toReal_ofNat,← Real.sqrt_eq_rpow,mul_comm]

theorem square_bound (hT : 0 < T) {f : Square T E} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ t ∂μ T, ‖f t‖ ≤ C) : ‖f‖ ≤ √T * C := by
  have h : ‖f‖ ≤ ‖Lp.const 2 (μ T) C‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf,Lp.coeFn_const 2 (μ T) C] with t ht he
    rwa [he,Function.const_apply,Real.norm_of_nonneg hC]
  rwa [const_norm hT,Real.norm_of_nonneg hC] at h

theorem square_affine_bound (hT : 0 < T) {f : Square T E} {g : Square T F}
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf : ∀ᵐ t ∂μ T, ‖f t‖ ≤ B * ‖g t‖ + C) :
    ‖f‖ ≤ B * ‖g‖ + √T * C := by
  let v : Square T ℝ := (Lp.memLp g).norm.toLp _
  have hv : ∀ᵐ t ∂μ T, v t = ‖g t‖ := (Lp.memLp g).norm.coeFn_toLp
  have hvg : ‖v‖ ≤ ‖g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hv] with t ht
    rw [ht,norm_norm]
  refine le_trans (b := ‖B • v + Lp.const 2 (μ T) C‖) ?_ ?_
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf,hv,Lp.coeFn_add (B • v) (Lp.const 2 (μ T) C),
      Lp.coeFn_smul B v,Lp.coeFn_const 2 (μ T) C] with t ht he ha hb hc
    rw [ha,Pi.add_apply,hb,Pi.smul_apply,hc,Function.const_apply,smul_eq_mul,he,
      Real.norm_of_nonneg (add_nonneg (mul_nonneg hB (norm_nonneg _)) hC)]
    exact ht
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hB,const_norm hT,Real.norm_of_nonneg hC]
    exact add_le_add (mul_le_mul_of_nonneg_left hvg hB) le_rfl

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (hT : 0 < T) (B : E →L[ℝ] F →L[ℝ] G)

private theorem time_mem (u : C(Times T,E)) (f : Square T F) :
    MemLp (fun t => B (u (projIcc 0 T hT.le t)) (f t)) 2 (μ T) := by
  refine MemLp.of_le_mul (c := ‖B‖ * ‖u‖) (Lp.memLp f) ?_ ?_
  · exact measurable_pair_comp (B := fun p : E × F => B p.1 p.2)
      (by fun_prop) (u.continuous.comp continuous_projIcc).stronglyMeasurable.aestronglyMeasurable
      (Lp.memLp f).1
  · exact Eventually.of_forall fun t => (B.le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (u.norm_coe_le_norm _) (norm_nonneg B)) (norm_nonneg _))

private def timeValue (u : C(Times T,E)) (f : Square T F) : Square T G :=
  (time_mem hT B u f).toLp _

private theorem timeValue_ae (u : C(Times T,E)) (f : Square T F) :
    ∀ᵐ t ∂μ T, ∀ ht : t ∈ Icc 0 T, timeValue hT B u f t = B (u ⟨t,ht⟩) (f t) := by
  filter_upwards [(time_mem hT B u f).coeFn_toLp] with t he ht
  exact he.trans (by rw [projIcc_of_mem _ ht])

private def timeLinear : C(Times T,E) →ₗ[ℝ] Square T F →ₗ[ℝ] Square T G where
  toFun u := {
    toFun := timeValue hT B u
    map_add' f g := by
      apply Lp.ext
      filter_upwards [ae_time T,timeValue_ae hT B u (f+g),timeValue_ae hT B u f,
        timeValue_ae hT B u g,Lp.coeFn_add f g,
        Lp.coeFn_add (timeValue hT B u f) (timeValue hT B u g)] with t ht hs hf hg h h'
      rw [hs ht,h',Pi.add_apply,hf ht,hg ht,h,Pi.add_apply,map_add]
    map_smul' c f := by
      apply Lp.ext
      filter_upwards [ae_time T,timeValue_ae hT B u (c • f),timeValue_ae hT B u f,
        Lp.coeFn_smul c f,Lp.coeFn_smul c (timeValue hT B u f)] with t ht hs hf h h'
      rw [RingHom.id_apply,hs ht,h',Pi.smul_apply,hf ht,h,Pi.smul_apply,map_smul] }
  map_add' u v := by
    apply LinearMap.ext
    intro f
    change timeValue hT B (u+v) f = timeValue hT B u f + timeValue hT B v f
    apply Lp.ext
    filter_upwards [ae_time T,timeValue_ae hT B (u+v) f,timeValue_ae hT B u f,
      timeValue_ae hT B v f,Lp.coeFn_add (timeValue hT B u f) (timeValue hT B v f)]
      with t ht hs hu hv h
    rw [hs ht,h,Pi.add_apply,hu ht,hv ht,ContinuousMap.add_apply,map_add]
    rfl
  map_smul' c u := by
    apply LinearMap.ext
    intro f
    change timeValue hT B (c • u) f = c • timeValue hT B u f
    apply Lp.ext
    filter_upwards [ae_time T,timeValue_ae hT B (c • u) f,timeValue_ae hT B u f,
      Lp.coeFn_smul c (timeValue hT B u f)] with t ht hs hu h
    rw [hs ht,h,Pi.smul_apply,hu ht,ContinuousMap.smul_apply,map_smul]
    rfl

def applyTime : C(Times T,E) →L[ℝ] Square T F →L[ℝ] Square T G :=
  (timeLinear hT B).mkContinuous₂ ‖B‖ fun u f => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ae_time T,timeValue_ae hT B u f] with t ht h
    change ‖timeValue hT B u f t‖ ≤ _
    rw [h ht]
    exact (B.le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (u.norm_coe_le_norm _) (norm_nonneg B)) (norm_nonneg _))

theorem applyTime_ae (u : C(Times T,E)) (f : Square T F) :
    ∀ᵐ t ∂μ T, ∀ ht : t ∈ Icc 0 T, applyTime hT B u f t = B (u ⟨t,ht⟩) (f t) :=
  timeValue_ae hT B u f

def embedTime : C(Times T,E) →L[ℝ] Square T E :=
  (applyTime hT (ContinuousLinearMap.lsmul ℝ ℝ).flip).flip (Lp.const 2 (μ T) (1:ℝ))

theorem embedTime_ae (u : C(Times T,E)) :
    ∀ᵐ t ∂μ T, ∀ ht : t ∈ Icc 0 T, embedTime hT u t = u ⟨t,ht⟩ := by
  filter_upwards [applyTime_ae hT (ContinuousLinearMap.lsmul ℝ ℝ).flip u
    (Lp.const 2 (μ T) (1:ℝ)),Lp.coeFn_const 2 (μ T) (1:ℝ)] with t h he ht
  exact (h ht).trans (by rw [he]; exact one_smul ℝ _)

theorem embedTime_bound (u : C(Times T,E)) : ‖embedTime hT u‖ ≤ √T * ‖u‖ := by
  apply square_bound hT (norm_nonneg _)
  filter_upwards [ae_time T,embedTime_ae hT u] with t ht h
  rw [h ht]
  exact u.norm_coe_le_norm _

end Curvature.Parabolic.Coefficients
