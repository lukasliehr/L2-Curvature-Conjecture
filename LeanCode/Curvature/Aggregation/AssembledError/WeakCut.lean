import Curvature.Aggregation.AssembledError.CovectorSpace
import Curvature.Sobolev.WeakDerivative

/-!
# Weak differentials on the interior of a cut

For `st:zp-s147:errors`. On a compact subset of `(s,S) × ℝ³` the density `n√det g_t` has a
positive minimum and the observer lengths of the coordinate vectors are bounded. Convergence in
`L²(dV)` of scalars and of covector fields therefore implies convergence of the integrals against
compactly supported smooth tests for `dt dx`. Hence the weak derivative identity passes to limits
in `L²(dV)`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (Space)
open Optical.AngularGeometry
open Optical.Buffer (SliceFrame)
open Optical.NormalData (Event)
open Optical.PhaseSlab (slabVolume)
open Optical.Slab (side)
open Sobolev (HasWeakDeriv testD)

/-- The interior `(s,S) × ℝ³` of a cut. -/
def openCut (s S : ℝ) : Opens Event := ⟨Ioo s S ×ˢ univ,isOpen_Ioo.prod isOpen_univ⟩

theorem openCut_subset (s S : ℝ) : (openCut s S : Set Event) ⊆ Icc s S ×ˢ univ :=
  prod_mono Ioo_subset_Icc_self subset_rfl

variable {J : Time.Domain} (D : NormalSlab J Space Space) {s S : ℝ}

theorem slabVolume_apply {B : Set Event} (hB : MeasurableSet B) (hs : B ⊆ side J.carrier Space) :
    slabVolume D B = ∫⁻ p in B, ENNReal.ofReal (volumeDensity D p) := by
  rw [slabVolume_density,withDensity_apply _ hB,Measure.restrict_restrict hB,
    inter_eq_self_of_subset_left hs]

variable (hJ : Icc s S ⊆ J.carrier)
include hJ

theorem cutVolume_apply {B : Set Event} (hB : MeasurableSet B) (hs : B ⊆ Icc s S ×ˢ univ) :
    cutVolume D s S B = ∫⁻ p in B, ENNReal.ofReal (volumeDensity D p) := by
  rw [cutVolume,Measure.restrict_apply hB,inter_eq_self_of_subset_left hs]
  exact slabVolume_apply D hB (hs.trans (prod_mono hJ subset_rfl))

/-- On a compact part of the cut `dt dx` is dominated by `dV`, and `dV` is finite. -/
theorem compact_compare {K : Set Event} (hK : IsCompact K) (hKs : K ⊆ Icc s S ×ˢ univ) :
    (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (volume : Measure Event).restrict K ≤
      C • (cutVolume D s S).restrict K) ∧ cutVolume D s S K < ⊤ := by
  have hc : ContinuousOn (volumeDensity D) K :=
    (volumeDensity_continuous D).mono (hKs.trans (prod_mono hJ subset_rfl))
  obtain ⟨c,hc₀,hcK⟩ := hK.exists_forall_le' hc fun p hp =>
    volumeDensity_pos (D := D) (hJ (hKs hp).1)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  constructor
  · refine ⟨(ENNReal.ofReal c)⁻¹,ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc₀).ne',?_⟩
    refine Measure.le_iff.mpr fun A hA => ?_
    have hB : MeasurableSet (A ∩ K) := hA.inter hK.measurableSet
    rw [Measure.restrict_apply hA,Measure.smul_apply,Measure.restrict_apply hA,smul_eq_mul,
      cutVolume_apply D hJ hB (inter_subset_right.trans hKs)]
    have h : ENNReal.ofReal c * volume (A ∩ K) ≤
        ∫⁻ p in A ∩ K, ENNReal.ofReal (volumeDensity D p) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' hB fun p hp => ENNReal.ofReal_le_ofReal (hcK p hp.2)
    calc volume (A ∩ K) = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * volume (A ∩ K)) := by
          rw [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc₀).ne'
            ENNReal.ofReal_ne_top,one_mul]
      _ ≤ _ := mul_le_mul_right h _
  · rw [cutVolume_apply D hJ hK.measurableSet hKs]
    refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal C) hK.measurableSet fun p hp =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC p hp))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- The null sets of `dV` on a cut are null sets of `dt dx`. -/
theorem compact_ac {K : Set Event} (hK : IsCompact K) (hKs : K ⊆ Icc s S ×ˢ univ) :
    (volume : Measure Event).restrict K ≪ cutVolume D s S := by
  obtain ⟨⟨C,-,hC⟩,-⟩ := compact_compare D hJ hK hKs
  exact (Measure.absolutelyContinuous_of_le_smul hC).trans
    Measure.restrict_le_self.absolutelyContinuous

/-- The integral of a square integrable function over a compact part of the cut. -/
theorem compact_bound {K : Set Event} (hK : IsCompact K) (hKs : K ⊆ Icc s S ×ˢ univ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ G : Event → ℝ, AEStronglyMeasurable G (cutVolume D s S) →
      ∫⁻ p in K, ‖G p‖ₑ ≤ C * eLpNorm G 2 (cutVolume D s S) := by
  obtain ⟨⟨C,hC₀,hC⟩,hf⟩ := compact_compare D hJ hK hKs
  refine ⟨C * cutVolume D s S K ^ (1/2 : ℝ),
    ENNReal.mul_ne_top hC₀ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf.ne),fun G hG => ?_⟩
  have h₁ : ∫⁻ p in K, ‖G p‖ₑ ≤ C * ∫⁻ p in K, ‖G p‖ₑ ∂cutVolume D s S := by
    rw [← smul_eq_mul,← lintegral_smul_measure]
    exact lintegral_mono' hC le_rfl
  have h₂ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
    (hG.mono_measure (Measure.restrict_le_self (s := K)))
  rw [eLpNorm_one_eq_lintegral_enorm,Measure.restrict_apply_univ] at h₂
  have h₃ : (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal : ℝ) = 1/2 := by norm_num
  rw [h₃] at h₂
  calc ∫⁻ p in K, ‖G p‖ₑ ≤ C * ∫⁻ p in K, ‖G p‖ₑ ∂cutVolume D s S := h₁
    _ ≤ C * (eLpNorm G 2 (cutVolume D s S) * cutVolume D s S K ^ (1/2 : ℝ)) := by
        gcongr
        exact h₂.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    _ = _ := by ring

/-- A test function times a continuous coefficient is bounded on `L²(dV)`. -/
theorem test_bound (φ : 𝓓(openCut s S, ℝ)) {m : Event → ℝ}
    (hm : ContinuousOn m (side J.carrier Space)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ G : Event → ℝ, AEStronglyMeasurable G (cutVolume D s S) →
      ∫⁻ p, ‖φ p‖ₑ * (‖m p‖ₑ * ‖G p‖ₑ) ≤ C * eLpNorm G 2 (cutVolume D s S) := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hKs : tsupport φ ⊆ Icc s S ×ˢ univ := φ.tsupport_subset.trans (openCut_subset s S)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (φ.continuous.continuousOn.mul (hm.mono (hKs.trans (prod_mono hJ subset_rfl))))
  obtain ⟨C,hC,h⟩ := compact_bound D hJ hK hKs
  refine ⟨ENNReal.ofReal B * C,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,fun G hG => ?_⟩
  have h₁ : ∫⁻ p, ‖φ p‖ₑ * (‖m p‖ₑ * ‖G p‖ₑ) =
      ∫⁻ p in tsupport φ, ‖φ p‖ₑ * (‖m p‖ₑ * ‖G p‖ₑ) := by
    refine (setLIntegral_eq_of_support_subset ?_).symm
    refine Function.support_subset_iff'.mpr fun p hp => ?_
    rw [image_eq_zero_of_notMem_tsupport hp,enorm_zero,zero_mul]
  rw [h₁,mul_assoc]
  refine (setLIntegral_mono' (g := fun p => ENNReal.ofReal B * ‖G p‖ₑ) hK.measurableSet
    fun p hp => ?_).trans ?_
  · rw [← mul_assoc,← enorm_mul]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB p hp)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact h G hG

omit hJ in
/-- The value of a covector on a fixed vector in terms of its observer length. -/
theorem covector_apply_le (F : SliceFrame D) {p : Event} (hp : p.1 ∈ J.carrier)
    (Z : Event →L[ℝ] ℂ) (v : Event) :
    ‖Z v‖ ≤ (∑ a, ‖coframe F p a v‖) * covLength D p Z := by
  have h := expand_apply F (p := p) (entries F p Z) v
  rw [expand_entries F hp] at h
  rw [h,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul,mul_comm,← entries_norm F hp]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ a) (norm_nonneg _)

theorem openCut_ae {p : Event → Prop} (h : ∀ᵐ x ∂cutVolume D s S, p x) :
    ∀ᵐ x ∂(volume : Measure Event).restrict (openCut s S), p x := by
  have hB : MeasurableSet (openCut s S : Set Event) := (openCut s S).isOpen.measurableSet
  have h₀ : cutVolume D s S ({x | ¬p x} ∩ openCut s S) = 0 :=
    measure_mono_null inter_subset_left (ae_iff.mp h)
  obtain ⟨A,hA,hAm,hA₀⟩ := exists_measurable_superset_of_null h₀
  have h₁ : cutVolume D s S (A ∩ openCut s S) = 0 := measure_mono_null inter_subset_left hA₀
  have hm : MeasurableSet (A ∩ openCut s S) := hAm.inter hB
  rw [cutVolume_apply D hJ hm (inter_subset_right.trans (openCut_subset s S))] at h₁
  have hc : AEMeasurable (fun p => ENNReal.ofReal (volumeDensity D p))
      ((volume : Measure Event).restrict (A ∩ openCut s S)) :=
    (((volumeDensity_continuous D).mono ((inter_subset_right.trans
      (openCut_subset s S)).trans (prod_mono hJ subset_rfl))).aemeasurable hm).ennreal_ofReal
  have h₂ := (lintegral_eq_zero_iff' hc).mp h₁
  have h₃ : ∀ᵐ x ∂(volume : Measure Event).restrict (A ∩ openCut s S), False := by
    filter_upwards [h₂,ae_restrict_mem hm] with x hx hx'
    exact (ENNReal.ofReal_pos.mpr
      (volumeDensity_pos (D := D) (hJ (openCut_subset s S hx'.2).1))).ne' hx
  have h₄ : (volume : Measure Event) (A ∩ openCut s S) = 0 := by
    have := ae_iff.mp h₃
    simpa using this
  rw [ae_restrict_iff' hB,ae_iff]
  refine measure_mono_null (fun x hx => ?_) h₄
  have hx' := Classical.not_imp.mp hx
  exact ⟨hA ⟨hx'.2,hx'.1⟩,hx'.1⟩

theorem openCut_measurable {F : Type*} [TopologicalSpace F] [PseudoMetrizableSpace F]
    {G : Event → F} (hG : AEStronglyMeasurable G (cutVolume D s S)) :
    AEStronglyMeasurable G ((volume : Measure Event).restrict (openCut s S)) :=
  ⟨hG.mk G,hG.stronglyMeasurable_mk,openCut_ae D hJ hG.ae_eq_mk⟩

/-- Square integrable functions for `dV` are locally integrable for `dt dx`. -/
theorem openCut_integrable {G : Event → ℂ} {m : Event → ℝ} {H : Event → ℝ}
    (hG : AEStronglyMeasurable G (cutVolume D s S)) (hm : ContinuousOn m (side J.carrier Space))
    (hH : MemLp H 2 (cutVolume D s S))
    (hle : ∀ p : Event, p.1 ∈ J.carrier → ‖G p‖ ≤ m p * H p) :
    LocallyIntegrableOn G (openCut s S) volume := by
  refine (locallyIntegrableOn_iff (openCut s S).isOpen.isLocallyClosed).mpr fun K hK hc => ?_
  have hKs := hK.trans (openCut_subset s S)
  obtain ⟨C,hC,h⟩ := compact_bound D hJ hc hKs
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (hm.mono (hKs.trans (prod_mono hJ subset_rfl)))
  refine ⟨(openCut_measurable D hJ hG).mono_measure (Measure.restrict_mono hK le_rfl),?_⟩
  have h₁ : ∫⁻ p in K, ‖G p‖ₑ ≤ ENNReal.ofReal B * ∫⁻ p in K, ‖H p‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hc.measurableSet fun p hp => ?_
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul ((norm_nonneg _).trans (hB p hp))]
    refine ENNReal.ofReal_le_ofReal ((hle p (hJ (hKs hp).1)).trans ((le_abs_self _).trans ?_))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB p hp) (abs_nonneg _)
  refine h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((h H hH.1).trans_lt ?_))
  exact ENNReal.mul_lt_top hC.lt_top hH.2

end Curvature.Aggregation.AssembledError
