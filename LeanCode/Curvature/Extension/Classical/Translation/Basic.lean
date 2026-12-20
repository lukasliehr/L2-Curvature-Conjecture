import Curvature.Extension.Classical.Representatives

/-!
# Translations of the actual coupled spaces

Lemma 42.5, `st:classical-extension:map`. A translation changes every
weight by a controlled factor. The domain of the correction stays the
whole trace-free kernel.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℕ} {ν : ℝ} {ι : Type} [Fintype ι] {L : Layout s ι}

theorem translate_ae {V : Type*} {f g : X → V} (h : X) (he : f =ᵐ[volume] g) :
    translate h f =ᵐ[volume] translate h g :=
  (measurePreserving_add_right volume h).quasiMeasurePreserving.ae he

theorem p_translate (h x : X) :
    p x ≤ p h * p (x + h) ∧ p (x + h) ≤ p h * p x := by
  have he := norm_sub_le (x + h) h
  rw [add_sub_cancel_right] at he
  unfold p
  constructor
  · nlinarith [mul_nonneg (norm_nonneg h) (norm_nonneg (x + h))]
  · nlinarith [norm_add_le x h, mul_nonneg (norm_nonneg h) (norm_nonneg x)]

theorem translated_power (h x : X) (a : ℝ) :
    p x ^ a ≤ p h ^ |a| * p (x + h) ^ a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, ← Real.mul_rpow (p_pos _).le (p_pos _).le]
    exact Real.rpow_le_rpow (p_pos _).le (p_translate h x).1 ha
  · have hh := Real.rpow_le_rpow_of_nonpos (p_pos _) (p_translate h x).2 ha
    rw [Real.mul_rpow (p_pos _).le (p_pos _).le] at hh
    rw [abs_of_nonpos ha, Real.rpow_neg (p_pos _).le, le_inv_mul_iff₀
      (Real.rpow_pos_of_pos (p_pos _) _)]
    exact hh

theorem Mem.translated {f : X → E} (hf : Mem ⊤ s ν f) (h : X) :
    Mem ⊤ s ν (translate h f) := by
  have hloc : LocalSobolev ⊤ s (translate h f) := by
    simpa only [one_smul, translate, add_comm h] using! hf.1.translated h zero_lt_one
  refine ⟨hloc, multiNorm_finite_iff.mpr fun α => ?_⟩
  have hd : derivative ⊤ α.val (translate h f) =ᵐ[volume] translate h (derivative ⊤ α.val f) := by
    simpa only [one_smul, one_pow, translate, add_comm h] using!
      hf.1.scaled_derivative 1 h zero_lt_one (mem_indices.mp α.property)
  have he : MemLp (term ⊤ ν α.val f) 2 volume := by
    rw [← vol_top]
    exact hf.term_mem α
  have ht := he.comp_measurePreserving (measurePreserving_add_right volume h)
  have hm := term_measurable hloc ν α
  rw [vol_top] at hm
  rw [termNorm, vol_top]
  refine (ht.of_le_mul (c := p h ^ |exponent ν α.val|) hm ?_).2
  filter_upwards [hd] with x hx
  simp only [Function.comp_apply, term, hx, translate, norm_smul,
    Real.norm_of_nonneg (multiplier_pos _ _ _).le]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (translated_power h x (exponent ν α.val)) (norm_nonneg _)

def translateSpace (h : X) (u : Space L E ν) : Space L E ν :=
  (u.mem.translated h).toSpace L

theorem translateSpace_repr (h : X) (u : Space L E ν) :
    (translateSpace h u).repr =ᵐ[volume] translate h u.repr := by
  rw [← vol_top]
  exact (u.mem.translated h).repr_toSpace L

theorem translateSpace_representative [FiniteDimensional ℝ E] (h : X) (u : A E) :
    A.representative (translateSpace h u) = translate h u.representative := by
  exact A.representative_unique _ (u.continuous_representative.comp
    (continuous_id.add continuous_const))
    ((translate_ae h u.representative_ae).trans (translateSpace_repr h u).symm)

def translateP (h : X) (u : P) : P :=
  WithLp.toLp 2 (translateSpace h u.fst, translateSpace h u.snd)

def translateCorrection (h : X) (z : Correction) : Correction :=
  ⟨translateP h z.val, by
    apply (mem_correctionSpace _).mpr
    have hz : (fun x => (entries (z.val.snd.repr x).val).trace) =ᵐ[volume] 0 := by
      rw [← vol_top]
      exact z.trace_zero
    apply Filter.Eventually.filter_mono (ae_mono (show vol ⊤ ≤ (volume : Measure X) by rw [vol_top]))
    filter_upwards [translateSpace_repr h z.val.snd, translate_ae h hz] with x hx he
    change (entries ((translateSpace h z.val.snd).repr x).val).trace = 0
    rw [hx]
    exact he⟩

def translateInput (h : X) (u : Input) : Input :=
  WithLp.toLp 1 (translateCorrection h u.fst, translateP h u.snd)

@[simp] theorem translateP_fst (h : X) (u : P) :
    (translateP h u).fst = translateSpace h u.fst := rfl
@[simp] theorem translateP_snd (h : X) (u : P) :
    (translateP h u).snd = translateSpace h u.snd := rfl
@[simp] theorem translateCorrection_val (h : X) (z : Correction) :
    (translateCorrection h z).val = translateP h z.val := rfl
@[simp] theorem translateInput_fst (h : X) (u : Input) :
    (translateInput h u).fst = translateCorrection h u.fst := rfl
@[simp] theorem translateInput_snd (h : X) (u : Input) :
    (translateInput h u).snd = translateP h u.snd := rfl

end Curvature.Extension.Classical
