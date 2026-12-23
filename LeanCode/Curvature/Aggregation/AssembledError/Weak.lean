import Curvature.Aggregation.AssembledError.Extend
import Curvature.Aggregation.AssembledError.WeakCut

/-!
# Restrictions and weak differentials of the extended errors

For `st:zp-s147:errors`. The extensions of the errors to the weighted completions commute with
the restriction to a later birth cut. At weight two the covector is the weak differential of the
scalar on the interior `(s,S) × ℝ³` of the cut, for the coordinate measure `dt dx`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (Space)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (diff)
open Optical.Buffer (SliceFrame)
open Optical.NormalData (Event Sign)
open Optical.Slab (side)
open Sobolev (Domain HasWeakDeriv hasWeakDeriv_of_contDiffOn integrable_test_smul testD)
open Strichartz (Annular)

section Limits

variable {J : Time.Domain} (D : NormalSlab J Space Space) {s S : ℝ} (hJ : Icc s S ⊆ J.carrier)

theorem field_length (Z : CovectorL2 D s S) :
    MemLp (fun p => covLength D p (Z.field p)) 2 (cutVolume D s S) := by
  refine ⟨((Z.entries_memLp (sliceFrame D)).1.norm).congr ?_,Z.field_finite⟩
  exact (cutVolume_mem D).mono fun p hp => entries_norm (sliceFrame D) hp _

/-- The bound of the entries of a covector on a fixed vector. -/
def entryWeight (v p : Event) : ℝ := ∑ a, ‖coframe (sliceFrame D) p a v‖

theorem entryWeight_continuous (v : Event) :
    ContinuousOn (entryWeight D v) (side J.carrier Space) :=
  continuousOn_finsetSum _ fun a _ =>
    ((coframe_continuous (sliceFrame D) a).clm_apply continuousOn_const).norm

theorem field_apply_measurable (Z : CovectorL2 D s S) (v : Event) :
    AEStronglyMeasurable (fun p => Z.field p v) (cutVolume D s S) :=
  Z.field_measurable.apply_continuousLinearMap v

include hJ

/-- The scalars and the entries of the covector fields are locally integrable for `dt dx`. -/
theorem locally_integrable (Y : Lp ℂ 2 (cutVolume D s S)) (Z : CovectorL2 D s S) (v : Event) :
    LocallyIntegrableOn Y (openCut s S) volume ∧
      LocallyIntegrableOn (fun p => Z.field p v) (openCut s S) volume := by
  constructor
  · exact openCut_integrable D hJ (Lp.aestronglyMeasurable Y)
      (m := fun _ => 1) continuousOn_const (Lp.memLp Y).norm fun p _ => (one_mul _).ge
  · exact openCut_integrable D hJ (field_apply_measurable D Z v) (entryWeight_continuous D v)
      (field_length D Z) fun p hp => covector_apply_le D (sliceFrame D) hp _ v

/-- Test integrals converge under a pointwise bound by a null sequence in `L²(dV)`. -/
theorem test_limit (φ : 𝓓(openCut s S, ℝ)) {m : Event → ℝ}
    (hm : ContinuousOn m (side J.carrier Space)) {G : ℕ → Event → ℂ} {G₀ : Event → ℂ}
    {H : ℕ → Event → ℝ} (hG : ∀ j, LocallyIntegrableOn (G j) (openCut s S) volume)
    (hG₀ : LocallyIntegrableOn G₀ (openCut s S) volume)
    (hH : ∀ j, AEStronglyMeasurable (H j) (cutVolume D s S))
    (hl : Tendsto (fun j => eLpNorm (H j) 2 (cutVolume D s S)) atTop (𝓝 0))
    (hle : ∀ j, ∀ᵐ p ∂cutVolume D s S, ‖G j p - G₀ p‖ ≤ m p * H j p) :
    Tendsto (fun j => ∫ p, φ p • G j p) atTop (𝓝 (∫ p, φ p • G₀ p)) := by
  obtain ⟨C,hC,h⟩ := test_bound D hJ φ hm
  refine tendsto_integral_of_L1 _ (integrable_test_smul hG₀ φ).aestronglyMeasurable
    (.of_forall fun j => integrable_test_smul (hG j) φ) ?_
  have h₀ : Tendsto (fun j => C * eLpNorm (H j) 2 (cutVolume D s S)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hl (.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀ (fun _ => bot_le)
    fun j => (lintegral_mono_ae ?_).trans (h (H j) (hH j))
  have h₁ := openCut_ae D hJ (hle j)
  rw [ae_restrict_iff' (openCut s S).isOpen.measurableSet] at h₁
  filter_upwards [h₁] with p hp
  by_cases hs : p ∈ (openCut s S : Set Event)
  · rw [← smul_sub,enorm_smul,← enorm_mul]
    gcongr
    rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hp hs).trans (le_abs_self _))
  · have h₂ : φ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hs (φ.tsupport_subset h')
    rw [h₂,zero_smul,zero_smul,sub_zero,enorm_zero]
    exact bot_le

/-- Weak derivatives pass to limits in `L²(dV)` of the scalars and the covector fields. -/
theorem weak_closed (v : Event) {Y : ℕ → Lp ℂ 2 (cutVolume D s S)} {Y₀ : Lp ℂ 2 (cutVolume D s S)}
    {Z : ℕ → CovectorL2 D s S} {Z₀ : CovectorL2 D s S} (hY : Tendsto Y atTop (𝓝 Y₀))
    (hZ : Tendsto Z atTop (𝓝 Z₀)) (hw : ∀ j, HasWeakDeriv volume (openCut s S) [v] (Y j)
      fun p => (Z j).field p v) :
    HasWeakDeriv volume (openCut s S) [v] Y₀ fun p => Z₀.field p v := by
  have hi := locally_integrable D hJ Y₀ Z₀ v
  refine ⟨hi.1,hi.2,fun φ => ?_⟩
  have h₁ : Tendsto (fun j => ∫ p, φ p • (Z j).field p v) atTop
      (𝓝 (∫ p, φ p • Z₀.field p v)) := by
    refine test_limit D hJ φ (entryWeight_continuous D v) (fun j => (hw j).target) hi.2
      (H := fun j p => covLength D p ((Z j - Z₀).field p)) (fun j => (field_length D _).1) ?_
      fun j => ?_
    · have h := (tendsto_iff_norm_sub_tendsto_zero.mp hZ)
      have h' := (ENNReal.continuous_ofReal.tendsto 0).comp h
      rw [ENNReal.ofReal_zero] at h'
      exact h'.congr fun j => CovectorL2.enorm_eq _
    · have hs : (Z j - Z₀).field =ᵐ[cutVolume D s S] fun p => (Z j).field p - Z₀.field p :=
        AEEqFun.coeFn_sub _ _
      filter_upwards [hs,cutVolume_mem D] with p hp hp'
      rw [hp,← sub_apply]
      exact covector_apply_le D (sliceFrame D) hp' _ v
  have h₂ : Tendsto (fun j => ∫ p, testD [v] φ p • Y j p) atTop
      (𝓝 (∫ p, testD [v] φ p • Y₀ p)) := by
    refine test_limit D hJ (testD [v] φ) (m := fun _ => 1) continuousOn_const
      (fun j => (hw j).source) hi.1 (H := fun j p => ‖Y j p - Y₀ p‖)
      (fun j => ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).norm) ?_
      fun j => .of_forall fun p => (one_mul _).ge
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hY).congr fun j => ?_
    rw [← eLpNorm_norm]
    rfl
  refine tendsto_nhds_unique h₁ ((h₂.const_smul ((-1:ℝ) ^ [v].length)).congr fun j => ?_)
  exact ((hw j).equation φ).symm

end Limits

namespace PhaseProduct

variable {S : ℝ} (P : PhaseProduct S) (σ : Sign) {f : Domain 3 → ℂ} {s : ℝ}

/-- The classical errors are smooth in the interior, with the covector as differential. -/
theorem error_weak (hf : Annular f) (hs : 0 ≤ s) (v : Event) :
    HasWeakDeriv volume (openCut s S) [v] (P.error σ f) fun p => P.errorDiff σ f p v := by
  have hsub : (openCut s S : Set Event) ⊆ Icc 0 S ×ˢ univ :=
    (openCut_subset s S).trans (prod_mono (Icc_subset_Icc_left hs) subset_rfl)
  have h := hasWeakDeriv_of_contDiffOn (μ := (volume : Measure Event)) (Ω := openCut s S)
    (((P.error_smooth (σ := σ) hf).of_le (by simp)).mono hsub) v
  refine h.congr .rfl ?_
  refine (ae_restrict_mem (openCut s S).isOpen.measurableSet).mono fun p hp => ?_
  have hn : Icc 0 S ×ˢ univ ∈ 𝓝 p :=
    mem_of_superset ((openCut s S).isOpen.mem_nhds hp) hsub
  exact congrArg (fun L : Event →L[ℝ] ℂ => L v) (fderivWithin_of_mem_nhds hn).symm

end PhaseProduct

namespace ErrorRecord

variable {S : ℝ} {P : PhaseProduct S} {K η : ℝ} (h : ErrorRecord P K η) {s s' : ℝ}
    (hs : s ∈ Icc 0 S) (hs' : s' ∈ Icc 0 S) (σ : Sign)

/-- Restriction to a later cut commutes with the extension at weight one. -/
theorem extendOne_restrict (hl : s ≤ s') (x : Completed 1) :
    (h.extendOne hs' σ x : Event → ℂ) =ᵐ[P.cut s'] h.extendOne hs σ x := by
  have hm : P.cut s' ≤ P.cut s := cutVolume_mono P.slab hl
  refine limit_ae hm (((h.extendOne hs σ).continuous.tendsto x).comp (truncated_tendsto x x .rfl))
    (((h.extendOne hs' σ).continuous.tendsto x).comp (truncated_tendsto x x .rfl)) fun j => ?_
  change (h.extendOne hs' σ (core 1 _) : Event → ℂ) =ᵐ[P.cut s'] h.extendOne hs σ (core 1 _)
  rw [h.extendOne_core,h.extendOne_core]
  have hr : (h.scalarCore hs σ (truncated x j) : Event → ℂ) =ᵐ[P.cut s'] P.error σ _ :=
    hm.absolutelyContinuous.ae_le (h.scalarCore_ae hs σ _)
  exact (h.scalarCore_ae hs' σ _).trans hr.symm

/-- Restriction to a later cut commutes with the extension at weight two. -/
theorem extendTwo_restrict (hl : s ≤ s') (x : Completed 2) :
    ((h.extendTwo hs' σ x).fst : Event → ℂ) =ᵐ[P.cut s'] (h.extendTwo hs σ x).fst ∧
      (h.extendTwo hs' σ x).snd.field =ᵐ[P.cut s'] (h.extendTwo hs σ x).snd.field := by
  have hm : P.cut s' ≤ P.cut s := cutVolume_mono P.slab hl
  have hx := truncated_tendsto x x .rfl
  have h₁ := ((h.extendTwo hs σ).continuous.tendsto x).comp hx
  have h₂ := ((h.extendTwo hs' σ).continuous.tendsto x).comp hx
  constructor
  · refine limit_ae hm
      (((WithLp.continuous_fst (p := 1) (α := Lp ℂ 2 (P.cut s))
        (β := CovectorL2 P.slab s S)).tendsto _).comp h₁)
      (((WithLp.continuous_fst (p := 1) (α := Lp ℂ 2 (P.cut s'))
        (β := CovectorL2 P.slab s' S)).tendsto _).comp h₂) fun j => ?_
    change ((h.extendTwo hs' σ (core 2 _)).fst : Event → ℂ) =ᵐ[P.cut s']
      (h.extendTwo hs σ (core 2 _)).fst
    rw [h.extendTwo_core,h.extendTwo_core]
    have hr : (h.scalarCore hs σ (truncated x j) : Event → ℂ) =ᵐ[P.cut s'] P.error σ _ :=
      hm.absolutelyContinuous.ae_le (h.scalarCore_ae hs σ _)
    exact (h.scalarCore_ae hs' σ _).trans hr.symm
  · let F := sliceFrame P.slab
    have h₃ := limit_ae hm
      ((((CovectorL2.frameIsometry F).continuous.comp (WithLp.continuous_snd (p := 1)
        (α := Lp ℂ 2 (P.cut s)) (β := CovectorL2 P.slab s S))).tendsto _).comp h₁)
      ((((CovectorL2.frameIsometry F).continuous.comp (WithLp.continuous_snd (p := 1)
        (α := Lp ℂ 2 (P.cut s')) (β := CovectorL2 P.slab s' S))).tendsto _).comp h₂) fun j => by
      change (CovectorL2.toFrame F (h.extendTwo hs' σ (core 2 _)).snd : Event → _) =ᵐ[P.cut s']
        CovectorL2.toFrame F (h.extendTwo hs σ (core 2 _)).snd
      rw [h.extendTwo_core,h.extendTwo_core]
      filter_upwards [CovectorL2.toFrame_ae F (h.pairCore hs' σ (truncated x j)).snd,
        hm.absolutelyContinuous.ae_le
          (CovectorL2.toFrame_ae F (h.pairCore hs σ (truncated x j)).snd),
        h.covectorCore_ae hs' σ (truncated x j),
        hm.absolutelyContinuous.ae_le (h.covectorCore_ae hs σ (truncated x j))] with p k₁ k₂ k₃ k₄
      rw [k₁,k₂]
      exact congrArg (entries F p) (k₃.trans k₄.symm)
    filter_upwards [h₃,CovectorL2.toFrame_ae F (h.extendTwo hs' σ x).snd,
      hm.absolutelyContinuous.ae_le (CovectorL2.toFrame_ae F (h.extendTwo hs σ x).snd),
      cutVolume_mem P.slab] with p k₁ k₂ k₃ hp
    have k₄ : entries F p ((h.extendTwo hs' σ x).snd.field p) =
        entries F p ((h.extendTwo hs σ x).snd.field p) := k₂.symm.trans (k₁.trans k₃)
    rw [← expand_entries F hp ((h.extendTwo hs' σ x).snd.field p),k₄,expand_entries F hp]

/-- At weight two the covector is the weak differential of the scalar on the interior of the
cut. The entry on each vector is a weak derivative for `dt dx`. -/
theorem extendTwo_weak (x : Completed 2) (v : Event) :
    HasWeakDeriv volume (openCut s S) [v] (h.extendTwo hs σ x).fst
      fun p => (h.extendTwo hs σ x).snd.field p v := by
  have hJ : Icc s S ⊆ P.times.carrier := Icc_subset_Icc_left hs.1
  have h₁ := ((h.extendTwo hs σ).continuous.tendsto x).comp (truncated_tendsto x x .rfl)
  refine weak_closed P.slab hJ v
    (((WithLp.continuous_fst (p := 1) (α := Lp ℂ 2 (P.cut s))
      (β := CovectorL2 P.slab s S)).tendsto _).comp h₁)
    (((WithLp.continuous_snd (p := 1) (α := Lp ℂ 2 (P.cut s))
      (β := CovectorL2 P.slab s S)).tendsto _).comp h₁) fun j => ?_
  change HasWeakDeriv volume (openCut s S) [v] (h.extendTwo hs σ (core 2 _)).fst
    fun p => (h.extendTwo hs σ (core 2 _)).snd.field p v
  rw [h.extendTwo_core]
  refine (P.error_weak σ (annularData_rep (truncated x j)) hs.1 v).congr ?_ ?_
  · exact openCut_ae P.slab hJ (h.scalarCore_ae hs σ _).symm
  · refine openCut_ae P.slab hJ ?_
    filter_upwards [h.covectorCore_ae hs σ (truncated x j)] with p hp
    exact congrArg (fun L : Event →L[ℝ] ℂ => L v) hp.symm

end ErrorRecord
end Curvature.Aggregation.AssembledError
