import Curvature.Analysis.CalderonZygmund.Interpolation.Basic
import Curvature.Analysis.CalderonZygmund.Interpolation.Truncate

/-!
# Norming tests with bounded support

Lemma 11.19 (`st:cz-a:interpolation`). Test the actual Borel
representative of an arbitrary L² class on its bounded truncations.
The duality map is defined to be zero at zero by the last factor.
The output need not be known to belong to Lᵖ before applying the test.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal Topology SchwartzMap Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (pairing)

variable {p : ℝ}

theorem norm_power (hp : 0 < p) (f : X → ℂ) :
    eLpNorm f (ENNReal.ofReal p) volume ^ p = ∫⁻ x, ‖f x‖ₑ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne']

theorem pairing_bound (hp : 1 < p) (f g : L2) :
    ‖pairing ℂ f g‖ₑ ≤ eLpNorm f (ENNReal.ofReal p) volume *
      eLpNorm g (ENNReal.ofReal (p/(p-1))) volume := by
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (p/(p-1))) :=
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl).ennrealOfReal
  rw [pairing,L2.inner_def]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine (eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := ENNReal.ofReal p)
    (q := ENNReal.ofReal (p/(p-1))) (r := 1) (Lp.memLp f).1 (Lp.memLp g).1
    (fun z w => inner ℂ w z) 1 ?_).trans_eq ?_
  · filter_upwards with x
    simp [RCLike.inner_apply]
  · simp

def norming (p : ℝ) (f : X → ℂ) (x : X) : ℂ := ‖f x‖ ^ (p-2) • f x

theorem norm_norming (hp : 1 < p) (f : X → ℂ) (x : X) :
    ‖norming p f x‖ = ‖f x‖ ^ (p-1) := by
  by_cases hf : f x = 0
  · simp [norming,hf,Real.zero_rpow (sub_pos.mpr hp).ne']
  rw [norming,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_add_one (norm_ne_zero_iff.mpr hf),show p-2+1 = p-1 by ring]

theorem norming_test (hp : 1 < p) {f : X → ℂ} (hf : Measurable f) (n : ℕ) :
    Measurable (norming p (truncate f n)) ∧ HasCompactSupport (norming p (truncate f n)) ∧
    ∀ x, ‖norming p (truncate f n) x‖ ≤ (n:ℝ) ^ (p-1) := by
  have hm := truncate_measurable hf n
  refine ⟨(hm.norm.pow_const _).smul hm,?_,fun x => ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (truncate_compact f n) ?_
    intro x hx
    by_contra h
    exact hx (by simp [norming,image_eq_zero_of_notMem_tsupport h])
  · rw [norm_norming hp]
    exact Real.rpow_le_rpow (norm_nonneg _) (truncate_bound ..) (sub_pos.mpr hp).le

theorem norming_dual (hp : 1 < p) (f : X → ℂ) :
    eLpNorm (norming p f) (ENNReal.ofReal (p/(p-1))) volume =
      eLpNorm f (ENNReal.ofReal p) volume ^ (p-1) := by
  have h := sub_pos.mpr hp
  rw [← eLpNorm_norm]
  simp_rw [norm_norming hp]
  rw [eLpNorm_norm_rpow f h,← ENNReal.ofReal_mul' h.le,div_mul_cancel₀ _ h.ne']

theorem inner_norming (hp : 1 < p) (f : X → ℂ) (x : X) :
    inner ℂ (norming p f x) (f x) = ((‖f x‖ ^ p : ℝ) : ℂ) := by
  have hp₀ := zero_lt_one.trans hp
  by_cases hx : f x = 0
  · simp [hx,Real.zero_rpow hp₀.ne']
  have he : ‖f x‖ ^ (p-2) * ‖f x‖ ^ 2 = ‖f x‖ ^ p := by
    rw [← Real.rpow_two,← Real.rpow_add (norm_pos_iff.mpr hx),sub_add_cancel]
  rw [norming,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_left,inner_self_eq_norm_sq_to_K]
  erw [
    Complex.conj_ofReal,← Complex.ofReal_pow,← Complex.ofReal_mul,he]

theorem pairing_norming (hp : 1 < p) (f : L2) (n : ℕ)
    (h₂ : MemLp (norming p (truncate f n)) 2 volume) :
    ‖pairing ℂ f (h₂.toLp _)‖ₑ = eLpNorm (truncate f n) (ENNReal.ofReal p) volume ^ p := by
  have hp₀ := zero_lt_one.trans hp
  have hf := (Lp.stronglyMeasurable f).measurable
  have hi := (truncate_memLp hf n (ENNReal.ofReal p)).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp₀.le] at hi
  have he : pairing ℂ f (h₂.toLp _) = ∫ x, ((‖truncate f n x‖ ^ p : ℝ) : ℂ) := by
    rw [pairing,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [hx,← inner_norming hp]
    by_cases h : x ∈ truncationSet f n
    · simp [truncate, h]
    · simp [norming,truncate,h]
  rw [he,integral_complex_ofReal,← ofReal_norm,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg (fun _ => by positivity)),
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity),norm_power hp₀]
  exact lintegral_congr fun _ =>
    (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le).symm.trans (by rw [ofReal_norm])

theorem testing (hp : 1 < p) (f : L2) {M : ℝ≥0∞}
    (h : ∀ (g : X → ℂ), Measurable g → HasCompactSupport g → (∃ c : ℝ, ∀ x, ‖g x‖ ≤ c) →
      ∀ h₂ : MemLp g 2 volume, ‖pairing ℂ f (h₂.toLp g)‖ₑ ≤
        M * eLpNorm g (ENNReal.ofReal (p/(p-1))) volume) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ M := by
  have hf := (Lp.stronglyMeasurable f).measurable
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := truncate f) (.of_forall fun n => ?_)
    (fun n => (truncate_measurable hf n).aestronglyMeasurable) (.of_forall (truncate_limit f))
  obtain ⟨hm,hc,hb⟩ := norming_test hp hf n
  have h₂ : MemLp (norming p (truncate f n)) 2 volume :=
    hc.memLp_of_bound hm.aestronglyMeasurable _ (.of_forall hb)
  have he := h _ hm hc ⟨_,hb⟩ h₂
  rw [pairing_norming hp,norming_dual hp] at he
  let a := eLpNorm (truncate f n) (ENNReal.ofReal p) volume
  have ha : a < ⊤ := (truncate_memLp hf n _).2
  rcases eq_or_ne a 0 with hz|hz
  · exact hz.trans_le zero_le
  have hq := sub_pos.mpr hp
  apply (ENNReal.mul_le_mul_iff_left
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hz) ha.ne (p := p-1)).ne'
    ((ENNReal.rpow_lt_top_iff_of_pos hq).mpr ha).ne).mp
  have hh : a * a ^ (p-1) = a ^ p := by
    simpa using (ENNReal.rpow_add_of_nonneg (x := a) 1 (p-1) zero_le_one hq.le).symm
  exact hh.trans_le he

end Curvature.Elliptic.CZ
