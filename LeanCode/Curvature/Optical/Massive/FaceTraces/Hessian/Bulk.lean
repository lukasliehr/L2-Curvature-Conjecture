import Curvature.Optical.Massive.Setting
import Curvature.Optical.Massive.Leaf
import Curvature.Optical.CutTrace.Bulk
import Curvature.Fourier.ProductL2
import Curvature.Optical.Hodge.Sections

/-!
# Curvature times a bounded path in the fixed frame

First compare area with Lebesgue measure and restrict time to the
closed interval subtype. A joint version of the path then gives the
L² time family with the required slice values.
-/

open Filter MeasureTheory Set TopologicalSpace Manifold
open scoped ENNReal ContDiff Topology Real Manifold
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X slab)
open Sobolev (L2Class)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (joint slice mem_slice coe_slice slice_mem)

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L]
    {C₀ h η s : ℝ} (H : Face C₀ h η s E L) (hc : h + η ≤ (2*C₀)⁻¹)

theorem gauss_mem :
    let k := fun z : Time s × X => ((H.family hc).slice z.1).gauss z.2
    Continuous k ∧ MemLp k 2 ((intervalMeasure s).prod volume) ∧
      eLpNorm k 2 ((intervalMeasure s).prod volume) ≤ ENNReal.ofReal (2*C₀) := by
  let i := Prod.map (Subtype.val : Time s → ℝ) (id : X → X)
  have hsub : MeasurePreserving (Subtype.val : Time s → ℝ) (intervalMeasure s) (Sharp.time s) :=
    measurePreserving_subtype_coe measurableSet_Icc
  have hi : MeasurePreserving i ((intervalMeasure s).prod volume) (slab s) :=
    hsub.prod (MeasurePreserving.id volume)
  have hj : Continuous i := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let g := CutTrace.gauss H.toSetting
  have hg := (CutTrace.gauss_smooth H.toSetting).continuousOn
  have hv : Continuous (g ∘ i) := hg.comp_continuous hj (fun z => ⟨z.1.property,trivial⟩)
  have hJ : ∀ᵐ z ∂slab s, (2:ℝ)⁻¹ ≤ H.J z ∧ H.J z ≤ 2 := by
    rw [Sharp.slab_closed]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
    let t : Time s := ⟨z.1,hz.1⟩
    rw [← atTime_J H.toSetting t z.2]
    rw [← one_div]
    exact ((H.family hc).slice t).J_range z.2
  have h₁ : eLpNorm g 2 (CutTrace.areaSlab H.toSetting) ≤ ENNReal.ofReal (C₀*η) :=
    le_trans le_self_add (le_trans le_self_add (le_trans le_self_add H.energy_bound))
  have h₂ : eLpNorm (g ∘ i) 2 ((intervalMeasure s).prod volume) ≤ ENNReal.ofReal (2*C₀) := by
    rw [eLpNorm_comp_measurePreserving (CutTrace.slab_measurable hg) hi]
    refine (Sharp.Frame.norm_bounds (by norm_num : (0:ℝ) < 2) hJ g 2).2.trans ?_
    have ht := (H.slices ⟨0,left_mem_Icc.mpr H.time.1.le⟩).size.2
    have h₀ := zero_lt_one.trans_le H.one
    rw [ENNReal.toReal_ofNat,← Real.sqrt_eq_rpow,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by norm_num))
      (h₁.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right h₀.le ht)))
  exact ⟨hv,⟨hv.aestronglyMeasurable,h₂.trans_lt ENNReal.ofReal_lt_top⟩,h₂⟩

local instance : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
  (Fourier.separable_euclidean_L2 2 ℝ).1

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [NormedSpace ℝ V] [FiniteDimensional ℂ V] {B : ℝ}

theorem bulk_curvature (A : W →L[ℂ] V) (u : Time s → L2Class 2 W) (hu : Continuous u)
    (hB : 0 ≤ B) (hb : ∀ t, eLpNorm (u t) ⊤ volume ≤ ENNReal.ofReal B) :
    ∃ k : Time s → L2Class 2 V, MemLp k 2 (intervalMeasure s) ∧
      (∀ᵐ t ∂intervalMeasure s, ⇑(k t) =ᵐ[volume]
        fun x => ((H.family hc).slice t).gauss x • A (u t x)) ∧
      eLpNorm k 2 (intervalMeasure s) ≤ ENNReal.ofReal (‖A‖ * (2*C₀)) * ENNReal.ofReal B := by
  letI : ProperSpace W := FiniteDimensional.proper ℂ W
  letI : ProperSpace V := FiniteDimensional.proper ℂ V
  obtain ⟨f,hf,he⟩ := joint hu.stronglyMeasurable
  have ht : ∀ᵐ z ∂(intervalMeasure s).prod volume, ‖f z‖ ≤ B := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hf.norm.measurable measurable_const)).mpr
      (.of_forall fun t => ?_)
    filter_upwards [he t,enorm_ae_le_eLpNormEssSup (u t) volume] with x hx hx'
    rw [hx,← toReal_enorm]
    have hn := hb t
    rw [eLpNorm_exponent_top] at hn
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx'.trans hn)).trans_eq
      (ENNReal.toReal_ofReal hB)
  let g := fun z : Time s × X => ((H.family hc).slice z.1).gauss z.2
  obtain ⟨hg,hm,hn⟩ := gauss_mem H hc
  let v (z : Time s × X) := g z • A (f z)
  have hv : StronglyMeasurable v := hg.stronglyMeasurable.smul
    (A.continuous.comp_stronglyMeasurable hf)
  have hw : ∀ᵐ z ∂(intervalMeasure s).prod volume, ‖v z‖ ≤ (‖A‖*B)*‖g z‖ := by
    filter_upwards [ht] with z hz
    rw [show v z = _ from rfl,norm_smul,mul_comm (‖A‖ * B)]
    exact mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) (norm_nonneg _)
  have hV := hm.of_le_mul hv.aestronglyMeasurable hw
  obtain ⟨hk,heq⟩ := mem_slice hv hV
  refine ⟨slice volume v,hk,?_,heq.trans_le ?_⟩
  · filter_upwards [slice_mem hv hV] with t ht'
    exact (coe_slice ht').trans ((he t).mono fun x hx => congrArg (fun w => g (t,x) • A w) hx)
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hw 2).trans
      ((mul_le_mul_right hn _).trans_eq ?_)
    rw [ENNReal.ofReal_mul (norm_nonneg A),ENNReal.ofReal_mul (norm_nonneg A)]
    ac_rfl

end Curvature.Optical.Massive.FaceTraces
