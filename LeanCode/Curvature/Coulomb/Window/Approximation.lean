import Curvature.Coulomb.Window.Kato
import Curvature.Restart.Completed.Background.Density
import Curvature.Sequence.DistanceCutoffs

/-!
# Approximation of smooth fields and Sobolev bounds

Lemma `st:a15-coulomb:approximation`. At `q = 2` the distance cutoffs of the complete slice
are used, and at `q = 6` the cutoffs of the exhaustion (E). The only term which is not
handled by dominated convergence is `dχ ⊗ F`. It is small by the gradient bound, or by
Hölder on the complement of the compact set. The Sobolev inequality is applied to the
regularized lengths of the cut-off fields, and two limits remove both parameters.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Observer (OrthoFrame)
open Sequence.Bundle (dTensor)
open DivCurl.Recovery.Kato (regularize)
open Restart.Completed.Background (tendsto_eLpNorm_zero)

local notation "I" => 𝓘(ℝ, X)

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}
    {g : BilinearField I M} (hg : IsRiemannian I g) {U : Field M V i}

/-- The regularized length is smooth, and its differential is bounded by `|∇F|`. -/
theorem Smooth.regularized (hU : Smooth U) {ε : ℝ} (hε : 0 < ε) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (regularize (length hg U) ε) ∧
    ∀ p, length hg (differential (regularize (length hg U) ε)) p ≤
      length hg (cov hg.toSmoothMetric U) p := by
  have hs := hU.length_sq_smooth hg
  refine ⟨Optical.RegularizedLength.smooth hs hε,fun p => ?_⟩
  obtain ⟨b,ho,hd⟩ := hU.length_sq_derivative hg p
  refine le_of_sq_le_sq ?_ (length_nonneg hg _ p)
  rw [length_differential_frame hg ho,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    length,Sequence.Bundle.length_sq hg ho,DivCurl.sum_tuples_succ]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Optical.RegularizedLength.derivative hs hε p (b c) (hd (b c)),Real.norm_eq_abs,sq_abs,
    div_pow,Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
  have he (J : Fin i → Fin 3) : b ∘ (Fin.cons c J : Fin (i+1) → Fin 3) = Fin.cons (b c) (b ∘ J) :=
    funext fun j => by cases j using Fin.cases <;> rfl
  simp only [he]
  let A : (Fin i → Fin 3) → V := fun J => cov hg.toSmoothMetric U p (Fin.cons (b c) (b ∘ J))
  let B : (Fin i → Fin 3) → V := fun J => U p (b ∘ J)
  have h₁ : (∑ J, ⟪A J,B J⟫) ^ 2 ≤ (∑ J, ‖A J‖ ^ 2) * ∑ J, ‖B J‖ ^ 2 := by
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun J => ‖A J‖)
      fun J => ‖B J‖)
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun J _ => abs_real_inner_le_norm _ _)) 2
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [length,Sequence.Bundle.length_sq hg ho]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Fields vanishing outside a compact set. -/
def HasCompact (U : Field M V i) : Prop := ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, U x = 0

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

/-- The Sobolev inequality for smooth fields with compact support. -/
theorem Smooth.sobolev_compact {C : ℝ} (hS : IsSobolev hg C) (hU : Smooth U)
    (hK : HasCompact U) : eLpNorm (length hg U) 6 (volumeMeasure hg) ≤
      ENNReal.ofReal C * eLpNorm (length hg (cov hg.toSmoothMetric U)) 2 (volumeMeasure hg) := by
  obtain ⟨K,hK,hz⟩ := hK
  have hb (n : ℕ) : eLpNorm (regularize (length hg U) (1 / (n+1:ℝ))) 6 (volumeMeasure hg) ≤
      ENNReal.ofReal C * eLpNorm (length hg (cov hg.toSmoothMetric U)) 2 (volumeMeasure hg) := by
    have ht : (0:ℝ) < 1 / (n+1:ℝ) := by positivity
    obtain ⟨hs,hd⟩ := hU.regularized hg ht
    have hc : HasCompactSupport (regularize (length hg U) (1 / (n+1:ℝ))) := by
      refine HasCompactSupport.intro hK fun x hx => ?_
      have h₀ : length hg U x = 0 := (Sequence.Bundle.length_eq_zero hg U x).mpr (hz x hx)
      rw [regularize,h₀,zero_pow two_ne_zero,zero_add,Real.sqrt_sq ht.le,sub_self]
    refine ((isSobolev_iff hg hS.1).mp hS ⟨_,hs,hc⟩).trans (mul_le_mul_right ?_ _)
    refine eLpNorm_mono fun x => ?_
    rw [Real.norm_of_nonneg (length_nonneg hg _ x),Real.norm_of_nonneg (length_nonneg hg _ x)]
    exact hd x
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n : ℕ => regularize (length hg U)
    (1 / (n+1:ℝ))) (fun n => (hU.regularized hg (by positivity)).1.continuous.aestronglyMeasurable)
    _ (.of_forall fun x => DivCurl.Recovery.Kato.limit (length_nonneg hg U x))).trans ?_
  exact (liminf_le_liminf (.of_forall hb)).trans_eq (liminf_const _)

/-- Cutoffs for which the commutator term tends to zero. -/
structure CutoffSequence (F : Field M V i) (χ : ℕ → M → ℝ) : Prop where
  test : ∀ n, χ n ∈ Tests M ℝ
  range : ∀ n x, χ n x ∈ Icc (0:ℝ) 1
  limit : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)
  small : Tendsto (fun n => eLpNorm (fun x => length hg (differential (χ n)) x * length hg F x) 2
    (volumeMeasure hg)) atTop (𝓝 0)

/-- The distance cutoffs, for square-integrable fields on a complete slice. -/
theorem cutoffs_two (hs : IsSlice hg) {F : Field M V i}
    (hF : eLpNorm (length hg F) 2 (volumeMeasure hg) < ⊤) :
    ∃ χ, CutoffSequence hg F χ := by
  obtain ⟨χ,hχ,hl⟩ := Sequence.integer_cutoffs hg hs.complete
  refine ⟨χ,fun n => ⟨(hχ n).1,(hχ n).2.1⟩,fun n => (hχ n).2.2.1,hl,?_⟩
  have hb (n : ℕ) (x : M) : length hg (differential (χ n)) x ≤ 3 / (n+1:ℝ) := by
    rw [length_differential,CoordinateDensity.differentialLength_real]
    exact (hχ n).2.2.2.2 x
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (3 / (n+1:ℝ)) *
      eLpNorm (length hg F) 2 (volumeMeasure hg)) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun n : ℕ => 3 / (n+1:ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3
      simpa only [mul_zero,mul_one_div] using h
    have h := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h₀) (Or.inr hF.ne)
    rwa [ENNReal.ofReal_zero,zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
  rw [norm_mul,Real.norm_of_nonneg (length_nonneg hg _ x)]
  exact mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _)

/-- The cutoffs of (E), for fields with finite sixth norm. -/
theorem cutoffs_six {C : ℝ} (hE : IsExhausted hg C) {F : Field M V i} (hF : Smooth F)
    (h₆ : eLpNorm (length hg F) 6 (volumeMeasure hg) < ⊤) :
    ∃ χ, CutoffSequence hg F χ := by
  obtain ⟨A⟩ := hE
  let R : ℕ → ℝ := fun n => (n:ℝ) + 1
  have hR (n) : 1 ≤ R n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hev (x : M) : ∀ᶠ n in atTop, x ∈ A.K (R n) := by
    obtain ⟨r,hr,hx⟩ := mem_iUnion₂.mp (A.cover.symm ▸ mem_univ x : x ∈ ⋃ r ∈ Ici (1:ℝ), A.K r)
    filter_upwards [(tendsto_atTop_add_const_right atTop (1:ℝ)
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop r)] with n hn
    exact A.nested r (R n) hr hn hx
  have hc := hF.length_continuous hg
  refine ⟨fun n => A.χ (R n),fun n => A.smooth _ (hR n),fun n => A.range _ (hR n),fun x => ?_,?_⟩
  · exact tendsto_const_nhds.congr' ((hev x).mono fun n hn => (A.one _ (hR n) x hn).symm)
  have hm (n) : MeasurableSet (A.K (R n)) := (A.compact _ (hR n)).isClosed.measurableSet
  have ht : Tendsto (fun n => eLpNorm ((A.K (R n))ᶜ.indicator (length hg F)) 6
      (volumeMeasure hg)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero (by norm_num) (by norm_num)
      (show MemLp (length hg F) 6 (volumeMeasure hg) from ⟨hc.aestronglyMeasurable,h₆⟩)
      (.of_forall fun n => hc.aestronglyMeasurable.indicator (hm n).compl)
      (.of_forall fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · exact (norm_indicator_le_norm_self _ x).trans_eq (Real.norm_of_nonneg (length_nonneg hg _ x))
    · exact tendsto_const_nhds.congr' ((hev x).mono fun n hn =>
        (indicator_of_notMem (notMem_compl_iff.mpr hn) _).symm)
  have ht' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) ht (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ => zero_le)
    fun n => ?_
  let χ := A.χ (R n)
  have hdc : Continuous (length hg (differential χ)) := by
    have hs := smooth_function.mpr (A.smooth _ (hR n)).1
    rw [← differential_eq hg.toSmoothMetric (A.smooth _ (hR n)).1]
    exact (hs.derivative hg.toSmoothMetric).length_continuous hg
  have he : (fun x => length hg (differential χ) x * length hg F x) =
      length hg (differential χ) • (A.K (R n))ᶜ.indicator (length hg F) := by
    funext x
    change _ = length hg (differential χ) x * _
    by_cases hx : x ∈ A.K (R n)
    · have h₀ : mvfderiv I χ x = 0 := by
        by_contra hne
        exact A.support _ (hR n) (subset_closure hne) hx
      have h₁ : differential χ x = 0 := by
        ext v
        rw [differential_apply,h₀]
        rfl
      rw [show length hg (differential χ) x = 0 from
        (Sequence.Bundle.length_eq_zero hg _ x).mpr h₁,zero_mul,zero_mul]
    · rw [indicator_of_mem (mem_compl hx)]
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  change eLpNorm (fun x => length hg (differential χ) x * length hg F x) 2 _ ≤ _
  rw [he]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6)
    (hc.aestronglyMeasurable.indicator (hm n).compl) hdc.aestronglyMeasurable).trans
    (mul_le_mul_left (A.three _ (hR n)) _)

variable {hg} {F : Field M V i} {χ : ℕ → M → ℝ}

namespace CutoffSequence

variable (h : CutoffSequence hg F χ) (hF : Smooth F)
include h hF

omit [T2Space M] in
theorem smooth (n : ℕ) : Smooth (fun p => χ n p • F p) := hF.smul (h.test n).1

omit [T2Space M] hF in
theorem compact (n : ℕ) : HasCompact (fun p => χ n p • F p) :=
  ⟨tsupport (χ n),(h.test n).2,fun x hx => by
    change χ n x • F x = 0
    rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]⟩

omit [T2Space M] hF in
private theorem bound (n : ℕ) (x : M) : |χ n x - 1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(h.range n x).1],by linarith [(h.range n x).2]⟩

omit h hF [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem length_error (c : M → ℝ) (U : Field M V i) (x : M) :
    length hg ((fun p => c p • U p) - U) x = |c x - 1| * length hg U x := by
  rw [← length_smul hg (fun p => c p - 1) U x]
  refine congrArg (fun W : Field M V i => length hg W x) (funext fun p => ?_)
  change c p • U p - U p = (c p - 1) • U p
  rw [sub_smul,one_smul]

omit [T2Space M] hF in
/-- The cutoff error of a smooth field tends to zero in each finite norm. -/
theorem error {k : ℕ} {W : Field M V k} (hW : Smooth W) {q : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ⊤)
    (hf : eLpNorm (length hg W) q (volumeMeasure hg) < ⊤) :
    Tendsto (fun n => eLpNorm (fun x => |χ n x - 1| * length hg W x) q (volumeMeasure hg))
      atTop (𝓝 0) := by
  have hc := hW.length_continuous hg
  refine tendsto_eLpNorm_zero hq₀ hq
    (show MemLp (length hg W) q (volumeMeasure hg) from ⟨hc.aestronglyMeasurable,hf⟩)
    (.of_forall fun n => ((((h.test n).1.continuous.sub continuous_const).abs).mul
      hc).aestronglyMeasurable) (.of_forall fun n => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (length_nonneg hg _ x))]
    exact mul_le_of_le_one_left (length_nonneg hg _ x) (h.bound n x)
  · have hl := (((h.limit x).sub_const 1).abs).mul_const (length hg W x)
    simpa only [sub_self,abs_zero,zero_mul] using hl

omit [T2Space M] in
theorem derivative_error (hd : eLpNorm (length hg (cov hg.toSmoothMetric F)) 2
    (volumeMeasure hg) < ⊤) :
    Tendsto (fun n => eLpNorm (length hg (cov hg.toSmoothMetric (fun p => χ n p • F p) -
      cov hg.toSmoothMetric F)) 2 (volumeMeasure hg)) atTop (𝓝 0) := by
  have hD := hF.derivative hg.toSmoothMetric
  have ht := (h.error hD two_ne_zero ENNReal.ofNat_ne_top hd).add h.small
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    fun n => ?_
  have hc₁ : Continuous (length hg (differential (χ n))) := by
    have hs := smooth_function.mpr (h.test n).1
    rw [← differential_eq hg.toSmoothMetric (h.test n).1]
    exact (hs.derivative hg.toSmoothMetric).length_continuous hg
  refine (eLpNorm_mono_real fun x => ?_).trans (eLpNorm_add_le
    ((((h.test n).1.continuous.sub continuous_const).abs).mul
      (hD.length_continuous hg)).aestronglyMeasurable
    (hc₁.mul (hF.length_continuous hg)).aestronglyMeasurable one_le_two)
  rw [Real.norm_of_nonneg (length_nonneg hg _ x),hF.cov_smul hg.toSmoothMetric (h.test n).1,
    add_sub_right_comm]
  refine (length_add_le hg _ _ x).trans_eq ?_
  rw [length_error,length_dTensor]
  rfl

end CutoffSequence

/-- The hypotheses on the exponent. -/
def Admissible (hg : IsRiemannian I g) (q : ℝ≥0∞) : Prop :=
  q = 2 ∨ q = 6 ∧ ∃ C, IsExhausted hg C

theorem exists_cutoffs (hs : IsSlice hg) {q : ℝ≥0∞} (hq : Admissible hg q) (hF : Smooth F)
    (hf : eLpNorm (length hg F) q (volumeMeasure hg) < ⊤) : ∃ χ, CutoffSequence hg F χ := by
  rcases hq with rfl | ⟨rfl,_,hE⟩
  · exact cutoffs_two hg hs hf
  · exact cutoffs_six hg hE hF hf

omit [T2Space M] in
/-- The cut-off fields converge in both norms. -/
theorem CutoffSequence.approximates {q : ℝ≥0∞} (hq : Admissible hg q) (h : CutoffSequence hg F χ)
    (hF : Smooth F) (hf : eLpNorm (length hg F) q (volumeMeasure hg) < ⊤)
    (hd : eLpNorm (length hg (cov hg.toSmoothMetric F)) 2 (volumeMeasure hg) < ⊤) :
    Tendsto (fun j => eLpNorm (length hg ((fun p => χ j p • F p) - F)) q (volumeMeasure hg) +
      eLpNorm (length hg (cov hg.toSmoothMetric (fun p => χ j p • F p) -
        cov hg.toSmoothMetric F)) 2 (volumeMeasure hg)) atTop (𝓝 0) := by
  have hq₀ : q ≠ 0 ∧ q ≠ ⊤ := by
    rcases hq with rfl | ⟨rfl,_⟩
    · exact ⟨two_ne_zero,ENNReal.ofNat_ne_top⟩
    · exact ⟨by norm_num,ENNReal.ofNat_ne_top⟩
  have ht := (h.error hF hq₀.1 hq₀.2 hf).add (h.derivative_error hF hd)
  rw [zero_add] at ht
  refine ht.congr fun n => ?_
  congr 2
  exact funext fun x => (CutoffSequence.length_error _ _ x).symm

/-- Approximation of a smooth field of any rank, in particular of an external one-form. -/
theorem approximation (hs : IsSlice hg) {q : ℝ≥0∞} (hq : Admissible hg q) (hF : Smooth F)
    (hf : eLpNorm (length hg F) q (volumeMeasure hg) < ⊤)
    (hd : eLpNorm (length hg (cov hg.toSmoothMetric F)) 2 (volumeMeasure hg) < ⊤) :
    ∃ φ : ℕ → Field M V i, (∀ j, Smooth (φ j)) ∧ (∀ j, HasCompact (φ j)) ∧
      Tendsto (fun j => eLpNorm (length hg (φ j - F)) q (volumeMeasure hg) +
        eLpNorm (length hg (cov hg.toSmoothMetric (φ j) - cov hg.toSmoothMetric F)) 2
          (volumeMeasure hg)) atTop (𝓝 0) := by
  obtain ⟨χ,h⟩ := exists_cutoffs hs hq hF hf
  exact ⟨fun n p => χ n p • F p,h.smooth hF,h.compact,h.approximates hq hF hf hd⟩

/-- The Sobolev inequality for smooth fields, with the constant of (S). -/
theorem sobolev_field {C : ℝ} (hS : IsSobolev hg C) (hs : IsSlice hg) {q : ℝ≥0∞}
    (hq : Admissible hg q) (hF : Smooth F)
    (hf : eLpNorm (length hg F) q (volumeMeasure hg) < ⊤)
    (hd : eLpNorm (length hg (cov hg.toSmoothMetric F)) 2 (volumeMeasure hg) < ⊤) :
    eLpNorm (length hg F) 6 (volumeMeasure hg) ≤
      ENNReal.ofReal C * eLpNorm (length hg (cov hg.toSmoothMetric F)) 2 (volumeMeasure hg) := by
  obtain ⟨χ,h⟩ := exists_cutoffs hs hq hF hf
  let D := cov hg.toSmoothMetric F
  let E := fun n => eLpNorm (length hg (cov hg.toSmoothMetric (fun p => χ n p • F p) - D)) 2
    (volumeMeasure hg)
  have hb (n : ℕ) : eLpNorm (length hg (fun p => χ n p • F p)) 6 (volumeMeasure hg) ≤
      ENNReal.ofReal C * (E n + eLpNorm (length hg D) 2 (volumeMeasure hg)) := by
    refine ((h.smooth hF n).sobolev_compact hg hS (h.compact n)).trans (mul_le_mul_right ?_ _)
    have hD := hF.derivative hg.toSmoothMetric
    have hDn := (h.smooth hF n).derivative hg.toSmoothMetric
    refine (eLpNorm_mono_real fun x => ?_).trans (eLpNorm_add_le
      ((hDn.sub hD).length_continuous hg).aestronglyMeasurable
      (hD.length_continuous hg).aestronglyMeasurable one_le_two)
    rw [Real.norm_of_nonneg (length_nonneg hg _ x)]
    refine le_trans (le_of_eq ?_) (length_add_le hg _ _ x)
    rw [sub_add_cancel]
  have hl : Tendsto (fun n => ENNReal.ofReal C * (E n + eLpNorm (length hg D) 2
      (volumeMeasure hg))) atTop
      (𝓝 (ENNReal.ofReal C * eLpNorm (length hg D) 2 (volumeMeasure hg))) := by
    have h₁ := (h.derivative_error hF hd).add_const (eLpNorm (length hg D) 2 (volumeMeasure hg))
    rw [zero_add] at h₁
    exact ENNReal.Tendsto.const_mul h₁ (Or.inr ENNReal.ofReal_ne_top)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n => length hg fun p => χ n p • F p)
    (fun n => ((h.smooth hF n).length_continuous hg).aestronglyMeasurable) (length hg F)
    (.of_forall fun x => ?_)).trans ?_
  · have hx := ((h.limit x).abs).mul_const (length hg F x)
    rw [abs_one,one_mul] at hx
    exact hx.congr fun n => (length_smul hg (χ n) F x).symm
  · exact (liminf_le_liminf (.of_forall hb)).trans_eq hl.liminf_eq

section Functions

variable {v : M → V}

/-- Approximation of a smooth function by tests, with the differential as derivative. -/
theorem approximation_function (hs : IsSlice hg) {q : ℝ≥0∞} (hq : Admissible hg q)
    (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) (hf : eLpNorm v q (volumeMeasure hg) < ⊤)
    (hd : eLpNorm (length hg (differential v)) 2 (volumeMeasure hg) < ⊤) :
    ∃ φ : ℕ → Tests M V, Tendsto (fun j => eLpNorm ((φ j).val - v) q (volumeMeasure hg) +
      eLpNorm (length hg (differential (φ j).val - differential v)) 2 (volumeMeasure hg))
        atTop (𝓝 0) := by
  have hF := smooth_function.mpr hv
  have hn (w : M → V) : eLpNorm (length hg (function w)) q (volumeMeasure hg) =
      eLpNorm w q (volumeMeasure hg) := by
    rw [show length hg (function w) = fun x => ‖w x‖ from funext (length_function hg w),
      eLpNorm_norm]
  have hf' : eLpNorm (length hg (function v)) q (volumeMeasure hg) < ⊤ := (hn v).trans_lt hf
  have he := differential_eq hg.toSmoothMetric hv
  obtain ⟨χ,h⟩ := exists_cutoffs hs hq hF hf'
  let φ : ℕ → Tests M V :=
    fun n => ⟨fun x => χ n x • v x,(h.test n).1.smul hv,(h.test n).2.smul_right⟩
  refine ⟨φ,(h.approximates hq hF hf' (by rwa [he])).congr fun n => ?_⟩
  rw [show (fun p => χ n p • function v p) = function (φ n).val from rfl,
    differential_eq hg.toSmoothMetric (φ n).property.1,he,← hn]
  rfl

theorem sobolev_function {C : ℝ} (hS : IsSobolev hg C) (hs : IsSlice hg) {q : ℝ≥0∞}
    (hq : Admissible hg q) (hv : ContMDiff I 𝓘(ℝ, V) ∞ v)
    (hf : eLpNorm v q (volumeMeasure hg) < ⊤)
    (hd : eLpNorm (length hg (differential v)) 2 (volumeMeasure hg) < ⊤) :
    eLpNorm v 6 (volumeMeasure hg) ≤
      ENNReal.ofReal C * eLpNorm (length hg (differential v)) 2 (volumeMeasure hg) := by
  have hn (p : ℝ≥0∞) : eLpNorm (length hg (function v)) p (volumeMeasure hg) =
      eLpNorm v p (volumeMeasure hg) := by
    rw [show length hg (function v) = fun x => ‖v x‖ from funext (length_function hg v),
      eLpNorm_norm]
  have h := sobolev_field hS hs hq (smooth_function.mpr hv) (by rwa [hn])
    (by rwa [differential_eq hg.toSmoothMetric hv])
  rwa [hn,differential_eq hg.toSmoothMetric hv] at h

end Functions

end Curvature.Coulomb
