import Curvature.Fourier.TimeSlices.Integrate
import Curvature.ProductSlab.Completed.Joint
import Curvature.ProductSlab.Impulse.CutIntegral
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Cut integration of continuous traces

Lemma `st:fd161-1:cut-path`. For bounded operators `A(t)` with continuous orbits and an integrable
family `h(s)` the path `Z(t) = ∫χ_s(t)A(t)h(s)ds` is continuous by dominated convergence, since the
integrand is continuous at t for every birth `s ≠ t`. A bounded linear map L to a Banach space sends
Z to the integral of the classes of `χ_sLA(·)h(s)` in `L²` of the time interval, by the theorem on
pointwise integrals of slices. Functions of time are defined on the line with the restricted
Lebesgue measure and paths on the closed interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse

variable {S C : ℝ} {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A family of operators with the uniform bound C and continuous orbits. -/
structure Orbits (A : Icc 0 S → X →L[ℂ] E) (C : ℝ) : Prop where
  bound : ∀ t, ‖A t‖ ≤ C
  continuous : ∀ h, Continuous fun t => A t h

theorem Orbits.nonneg {A : Icc 0 S → X →L[ℂ] E} (hA : Orbits A C) (hS : 0 < S) : 0 ≤ C :=
  (norm_nonneg _).trans (hA.bound ⟨0,le_rfl,hS.le⟩)

section Classes

/-- The nearest time of the closed interval. -/
def clamp (hS : 0 < S) (t : ℝ) : Icc 0 S := projIcc 0 S hS.le t

theorem clamp_continuous (hS : 0 < S) : Continuous (clamp hS) :=
  continuous_projIcc (h := hS.le)

theorem clamp_of (hS : 0 < S) (t : Icc 0 S) : clamp hS t = t := projIcc_val hS.le t

theorem clamp_mem (hS : 0 < S) {t : ℝ} (ht : t ∈ Icc 0 S) : (clamp hS t : ℝ) = t :=
  congrArg Subtype.val (projIcc_of_mem hS.le ht)

theorem trace_mem (hS : 0 < S) (L : E →L[ℂ] Y) (z : C(Icc 0 S, E)) :
    MemLp (fun t => L (z (clamp hS t))) 2 (stripTime 0 S) :=
  .of_bound (L.continuous.comp (z.continuous.comp (clamp_continuous hS))).aestronglyMeasurable
    (‖L‖ * ‖z‖) (.of_forall fun _ => L.le_opNorm_of_le (z.norm_coe_le_norm _))

/-- The class of `t ↦ Lz(t)` in `L²` of the time interval, for a continuous path z. -/
def traceL (hS : 0 < S) (L : E →L[ℂ] Y) : C(Icc 0 S, E) →L[ℂ] Lp Y 2 (stripTime 0 S) :=
  LinearMap.mkContinuous
    { toFun := fun z => (trace_mem hS L z).toLp _
      map_add' := fun z w => Lp.ext (by
        filter_upwards [(trace_mem hS L (z + w)).coeFn_toLp,(trace_mem hS L z).coeFn_toLp,
          (trace_mem hS L w).coeFn_toLp,Lp.coeFn_add ((trace_mem hS L z).toLp _)
            ((trace_mem hS L w).toLp _)] with t h₁ h₂ h₃ h₄
        rw [h₁,h₄,Pi.add_apply,h₂,h₃]
        exact map_add L _ _)
      map_smul' := fun c z => Lp.ext (by
        filter_upwards [(trace_mem hS L (c • z)).coeFn_toLp,(trace_mem hS L z).coeFn_toLp,
          Lp.coeFn_smul c ((trace_mem hS L z).toLp _)] with t h₁ h₂ h₃
        rw [RingHom.id_apply,h₁,h₃,Pi.smul_apply,h₂]
        exact map_smul L _ _) } (√S * ‖L‖) fun z => by
      refine (Lp.norm_le_of_ae_bound (C := ‖L‖ * ‖z‖) (by positivity) ?_).trans (le_of_eq ?_)
      · filter_upwards [(trace_mem hS L z).coeFn_toLp] with t ht
        change ‖(trace_mem hS L z).toLp _ t‖ ≤ _
        rw [ht]
        exact L.le_opNorm_of_le (z.norm_coe_le_norm _)
      · rw [measureUnivNNReal,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
          Real.sqrt_eq_rpow,mul_assoc]
        simp only [ENNReal.toReal_ofNat,ENNReal.coe_toNNReal_eq_toReal,
          ENNReal.toReal_ofReal hS.le,one_div]

theorem traceL_ae (hS : 0 < S) (L : E →L[ℂ] Y) (z : C(Icc 0 S, E)) :
    traceL hS L z =ᵐ[stripTime 0 S] fun t => L (z (clamp hS t)) := (trace_mem hS L z).coeFn_toLp

theorem traceL_norm (hS : 0 < S) (L : E →L[ℂ] Y) : ‖traceL hS L‖ ≤ √S * ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem time_level (t : ℝ) : stripTime 0 S (id ⁻¹' {t}) = 0 :=
  le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton t).le) bot_le

end Classes

variable {A : Icc 0 S → X →L[ℂ] E} (hA : Orbits A C)

/-- The orbits as a bounded linear map into the continuous paths. -/
def Orbits.orbit (hS : 0 < S) : X →L[ℂ] C(Icc 0 S, E) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun t => A t x,hA.continuous x⟩
      map_add' := fun x y => ContinuousMap.ext fun t => (A t).map_add x y
      map_smul' := fun c x => ContinuousMap.ext fun t => (A t).map_smul c x } C fun x =>
    (ContinuousMap.norm_le _ (mul_nonneg (hA.nonneg hS) (norm_nonneg x))).mpr fun t =>
      (A t).le_of_opNorm_le (hA.bound t) x

theorem Orbits.orbit_apply (hS : 0 < S) (x : X) (t : Icc 0 S) : hA.orbit hS x t = A t x := rfl

theorem Orbits.orbit_norm (hS : 0 < S) : ‖hA.orbit hS‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ (hA.nonneg hS) _

open Classical in
/-- The path `Z(t) = ∫_0^S χ_s(t)A(t)h(s)ds`, zero if this is not continuous. -/
def cutPath (A : Icc 0 S → X →L[ℂ] E) (h : ℝ → X) : C(Icc 0 S, E) :=
  if hc : Continuous fun t : Icc 0 S => ∫ s, mask ℂ s t • A t (h s) ∂stripTime 0 S then ⟨_,hc⟩
  else 0

section Path

variable {h : ℝ → X} (hh : Integrable h (stripTime 0 S))
include hh

theorem cut_integrable (t : Icc 0 S) :
    Integrable (fun s => mask ℂ s t • A t (h s)) (stripTime 0 S) := by
  refine ((A t).integrable_comp hh).bdd_smul 1
    (mask_joint.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (.of_forall fun s => mask_norm _ _)

include hA

theorem cut_continuous :
    Continuous fun t : Icc 0 S => ∫ s, mask ℂ s t • A t (h s) ∂stripTime 0 S := by
  refine continuous_iff_continuousAt.mpr fun t₀ => ?_
  refine continuousAt_of_dominated (bound := fun s => C * ‖h s‖)
    (.of_forall fun t => (cut_integrable hh t).1) (.of_forall fun t => .of_forall fun s => ?_)
    (hh.norm.const_mul C) ?_
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mask_norm _ _)).trans
      ((A t).le_of_opNorm_le (hA.bound t) _)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (time_level (S := S) (t₀:ℝ))] with s hs
    have hm : ∀ᶠ t : Icc 0 S in 𝓝 t₀, mask ℂ s (t:ℝ) = mask ℂ s (t₀:ℝ) :=
      continuous_subtype_val.continuousAt.eventually (mask_time (𝕜 := ℂ) (s := s) (Ne.symm hs))
    refine (((hA.continuous (h s)).continuousAt (x := t₀)).const_smul
      (mask ℂ s (t₀:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hm] with t ht
    rw [ht]
    rfl

theorem cutPath_apply (t : Icc 0 S) :
    cutPath A h t = ∫ s, mask ℂ s t • A t (h s) ∂stripTime 0 S := by
  rw [cutPath,dif_pos (cut_continuous hA hh)]
  rfl

/-- The path is the integral of the births before t. -/
theorem cutPath_interval (t : Icc 0 S) : cutPath A h t = ∫ s in (0:ℝ)..t, A t (h s) := by
  rw [cutPath_apply hA hh,intervalIntegral.integral_of_le t.2.1,← integral_Icc_eq_integral_Ioc]
  have he : (fun s => mask ℂ s t • A t (h s)) = (Iic (t:ℝ)).indicator fun s => A t (h s) := by
    funext s
    by_cases hs : s ≤ t
    · rw [mask_of_le hs,one_smul,indicator_of_mem (mem_Iic.mpr hs)]
    · rw [mask_of_lt (not_le.mp hs),zero_smul,indicator_of_notMem (mt mem_Iic.mp hs)]
  rw [he,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,show Icc (0:ℝ) S ∩ Iic (t:ℝ) = Icc (0:ℝ) t from Set.ext fun s =>
      ⟨fun hs => ⟨hs.1.1,hs.2⟩,fun hs => ⟨⟨hs.1,hs.2.trans t.2.2⟩,hs.2⟩⟩]

/-- The path vanishes at the first cap. -/
theorem cutPath_zero (hS : 0 < S) : cutPath A h ⟨0,le_rfl,hS.le⟩ = 0 := by
  rw [cutPath_interval hA hh]
  exact intervalIntegral.integral_same

theorem cutPath_norm (hS : 0 < S) : ‖cutPath A h‖ ≤ C * ∫ s, ‖h s‖ ∂stripTime 0 S := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (hA.nonneg hS)
    (integral_nonneg fun _ => norm_nonneg _))).mpr fun t => ?_
  rw [cutPath_apply hA hh,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hh.norm.const_mul C) (.of_forall fun s => ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mask_norm _ _)).trans
    ((A t).le_of_opNorm_le (hA.bound t) _)

variable (L : E →L[ℂ] Y) (hS : 0 < S)

/-- The masked classes `[t ↦ χ_s(t)LA(t)h(s)]` are integrable in the birth time. -/
theorem masked_integrable : Integrable (fun s => masked ℂ id s
    (traceL hS L (hA.orbit hS (h s)))) (stripTime 0 S) := by
  let T : X →L[ℂ] Lp Y 2 (stripTime 0 S) :=
    (traceL hS L).comp (hA.orbit hS)
  refine (hh.norm.const_mul ‖T‖).mono' (moving_map_ae (L := fun s => (masked ℂ id s).comp T)
    (fun x => masked_continuous (by norm_num) measurable_id time_level (T x)) measurable_id hh.1)
    (.of_forall fun s => ?_)
  exact (masked_le measurable_id s (T (h s))).trans (T.le_opNorm (h s))

variable [CompleteSpace E] [CompleteSpace Y]

/-- The class of LZ is the integral of the classes of the cut traces. -/
theorem cutPath_projection : traceL hS L (cutPath A h) =
    ∫ s, masked ℂ id s (traceL hS L (hA.orbit hS (h s)))
      ∂stripTime 0 S := by
  let k := hh.1.mk h
  let f : ℝ × ℝ → Y := fun z => mask ℂ z.1 z.2 • L (A (clamp hS z.2) (k z.1))
  have hf : StronglyMeasurable f := by
    refine mask_joint.stronglyMeasurable.smul (moving_map (L := fun t => L.comp (A t))
      (fun x => L.continuous.comp (hA.continuous x)) (b := fun z : ℝ × ℝ => clamp hS z.2)
      ((clamp_continuous hS).measurable.comp measurable_snd) (f := fun z : ℝ × ℝ => k z.1) ?_)
    exact hh.1.stronglyMeasurable_mk.comp_measurable measurable_fst
  have hs : ∀ᵐ s ∂stripTime 0 S, (fun t => f (s,t)) =ᵐ[stripTime 0 S] masked ℂ id s
      (traceL hS L (hA.orbit hS (h s))) := by
    filter_upwards [hh.1.ae_eq_mk] with s hs
    filter_upwards [masked_ae (𝕜 := ℂ) measurable_id s
      (traceL hS L (hA.orbit hS (h s))),
      traceL_ae hS L (hA.orbit hS (h s))] with t h₁ h₂
    rw [h₁,h₂]
    change mask ℂ s t • L (A (clamp hS t) (k s)) = mask ℂ s t • L (A (clamp hS t) (h s))
    rw [hs]
  have hj := (Fourier.TimeSlices.integrate_joint (masked_integrable hA hh L hS) hf hs).2.2
  refine Lp.ext (EventuallyEq.trans ?_ hj)
  filter_upwards [traceL_ae hS L (cutPath A h),
    ae_restrict_mem measurableSet_Icc] with t ht hm
  rw [ht]
  rw [cutPath_apply hA hh,← L.integral_comp_comm (cut_integrable hh _)]
  refine integral_congr_ae ?_
  filter_upwards [hh.1.ae_eq_mk] with s hs
  rw [map_smul,clamp_mem hS hm,hs]

end Path

/-- Lemma `st:fd161-1:cut-path`. The operators have the common bound C, for instance the supremum of
their norms, and h is integrable, so in particular a strongly measurable family with finite norm
integral is allowed. The target Y is any Banach space. -/
theorem cut_path [CompleteSpace E] (hA : Orbits A C) (hS : 0 < S) {h : ℝ → X}
    (hh : Integrable h (stripTime 0 S)) :
    (∀ t : Icc 0 S, Integrable (fun s => mask ℂ s t • A t (h s)) (stripTime 0 S) ∧
      cutPath A h t = ∫ s, mask ℂ s t • A t (h s) ∂stripTime 0 S ∧
      cutPath A h t = ∫ s in (0:ℝ)..t, A t (h s)) ∧
    cutPath A h ⟨0,le_rfl,hS.le⟩ = 0 ∧
    ‖cutPath A h‖ ≤ C * ∫ s, ‖h s‖ ∂stripTime 0 S ∧
    ∀ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (L : E →L[ℂ] Y),
      Integrable (fun s => masked ℂ id s (traceL hS L
        (hA.orbit hS (h s)))) (stripTime 0 S) ∧
      traceL hS L (cutPath A h) =
        ∫ s, masked ℂ id s (traceL hS L
          (hA.orbit hS (h s))) ∂stripTime 0 S :=
  ⟨fun t => ⟨cut_integrable hh t,cutPath_apply hA hh t,cutPath_interval hA hh t⟩,
    cutPath_zero hA hh hS,cutPath_norm hA hh hS,fun _ _ _ _ L =>
      ⟨masked_integrable hA hh L hS,cutPath_projection hA hh L hS⟩⟩

end Curvature.ProductSlab.Impulse
