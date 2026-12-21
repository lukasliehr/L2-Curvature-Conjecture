import Curvature.Analysis.Lorentz
import Curvature.Calculus.Powers

/-!
# Strict superlevels of the decreasing rearrangement

Parts (i) and (iv) of Lemma 11.22 (`st:cz-a:rearrangement`), and
part (1) of Lemma 31.17 (`st:strichartz-abs-a:lorentz-dyadic`). The
strict comparisons hold for infinite rearrangements and distributions.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Curvature.Lorentz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

section Strict

variable {E : Type*} [NNNorm E] {f : X → E} {a t : ℝ}

/-- The distribution rises to its value at a level from strictly higher levels. -/
theorem exists_above {y : ℝ≥0∞} (hy : y < distribution μ f a) :
    ∃ b : ℝ, a < b ∧ y < distribution μ f b := by
  obtain ⟨u, hu, ha, ht⟩ := exists_seq_strictAnti_tendsto a
  let S := fun n => {x | u n < (‖f x‖₊ : ℝ)}
  have hm : Monotone S := fun i j hij _ hx => lt_of_le_of_lt (hu.antitone hij) hx
  have hs : {x | a < (‖f x‖₊ : ℝ)} = ⋃ n, S n := by
    ext x
    rw [mem_setOf, mem_iUnion]
    exact ⟨fun hx => (ht.eventually (gt_mem_nhds hx)).exists,
      fun ⟨n, hn⟩ => (ha n).trans hn⟩
  rw [distribution, hs, hm.measure_iUnion, lt_iSup_iff] at hy
  obtain ⟨n, hn⟩ := hy
  exact ⟨u n, ha n, hn⟩

theorem right_continuous (μ : Measure X) (f : X → E) (a : ℝ) :
    ContinuousWithinAt (distribution μ f) (Ici a) a := by
  refine tendsto_order.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨b, hb, hd⟩ := exists_above hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with c hc
    exact hd.trans_le (antitone_distribution μ f (mem_Iio.mp hc).le)
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact (antitone_distribution μ f (mem_Ici.mp hb)).trans_lt hy

/-- Inversion uses strict superlevels even when equality holds on a set
of positive measure. We allow all real `t` with the extension by `ofReal`. -/
theorem lt_rearrangement_iff (ha : 0 ≤ a) :
    ENNReal.ofReal a < rearrangement μ f t ↔ ENNReal.ofReal t < distribution μ f a := by
  constructor
  · intro h
    exact lt_of_not_ge fun hd => h.not_ge (iInf_le_of_le a
      (iInf_le_of_le ha (iInf_le_of_le hd le_rfl)))
  · intro h
    obtain ⟨b, hb, hd⟩ := exists_above h
    apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mpr hb)
    refine le_iInf fun c => le_iInf fun _ => le_iInf fun hc => ENNReal.ofReal_le_ofReal ?_
    exact le_of_not_gt fun hcb => hd.not_ge ((antitone_distribution μ f hcb.le).trans hc)

theorem superlevel_set (μ : Measure X) (f : X → E) (ha : 0 ≤ a) :
    {t : ℝ | 0 < t ∧ ENNReal.ofReal a < rearrangement μ f t} =
      {t : ℝ | 0 < t ∧ ENNReal.ofReal t < distribution μ f a} := by
  simp only [lt_rearrangement_iff ha]

theorem volume_interval (b : ℝ≥0∞) :
    volume {t : ℝ | 0 < t ∧ ENNReal.ofReal t < b} = b := by
  simpa using power_integral zero_lt_one b

theorem equimeasurable (μ : Measure X) (f : X → E) (ha : 0 ≤ a) :
    volume {t : ℝ | 0 < t ∧ ENNReal.ofReal a < rearrangement μ f t} = distribution μ f a := by
  rw [superlevel_set μ f ha, volume_interval]

end Strict

section Order
variable {E F : Type*} [NNNorm E] [NNNorm F] {f : X → E} {g : X → F}

theorem distribution_mono (h : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ ‖g x‖₊) :
    distribution μ f ≤ distribution μ g := by
  intro a
  apply measure_mono_ae
  filter_upwards [h] with x hx using fun hy => lt_of_lt_of_le hy (NNReal.coe_le_coe.mpr hx)

theorem rearrangement_mono_of_distribution {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {u : Y → F} (h : distribution μ f ≤ distribution ν u) :
    rearrangement μ f ≤ rearrangement ν u := by
  intro t
  refine le_iInf fun a => le_iInf fun ha => le_iInf fun hd => ?_
  exact iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le ((h a).trans hd) le_rfl))

theorem rearrangement_mono (h : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ ‖g x‖₊) :
    rearrangement μ f ≤ rearrangement μ g :=
  rearrangement_mono_of_distribution (distribution_mono h)

theorem one_mono (h : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ ‖g x‖₊) (p : ℝ) : one μ f p ≤ one μ g p :=
  lintegral_mono fun t => mul_le_mul_right (rearrangement_mono h t) _

theorem weak_mono (h : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ ‖g x‖₊) (p : ℝ) : weak μ f p ≤ weak μ g p :=
  iSup_mono fun t => iSup_mono fun _ => mul_le_mul_right (rearrangement_mono h t) _

end Order

section Scaling
variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem distribution_smul (μ : Measure X) (f : X → E) {c : 𝕜} (hc : c ≠ 0) (a : ℝ) :
    distribution μ (c • f) a = distribution μ f (a / ‖c‖) := by
  change μ {x | a < ‖c • f x‖} = μ {x | a / ‖c‖ < ‖f x‖}
  simp only [norm_smul, div_lt_iff₀ (norm_pos_iff.mpr hc), mul_comm ‖c‖]

theorem rearrangement_zero (μ : Measure X) (t : ℝ) :
    rearrangement μ (fun _ => (0 : E)) t = 0 := by
  apply le_antisymm _ zero_le
  rw [← not_lt, ← ENNReal.ofReal_zero, lt_rearrangement_iff le_rfl]
  simp [distribution]

/-- Scaling at a zero scalar uses the extended product `0 * ∞ = 0`. -/
theorem rearrangement_smul (μ : Measure X) (f : X → E) (c : 𝕜) (t : ℝ) :
    rearrangement μ (c • f) t = ENNReal.ofReal ‖c‖ * rearrangement μ f t := by
  by_cases hc : c = 0
  · subst c
    rw [zero_smul, norm_zero, ENNReal.ofReal_zero, zero_mul]
    exact rearrangement_zero μ t
  have hp := norm_pos_iff.mpr hc
  apply eq_of_forall_lt_iff
  intro b
  by_cases hb : b = ∞
  · simp [hb]
  have ha := ENNReal.toReal_nonneg (a := b)
  rw [← ENNReal.ofReal_toReal hb, lt_rearrangement_iff ha, distribution_smul μ f hc,
    ← lt_rearrangement_iff (div_nonneg ha hp.le), ENNReal.ofReal_div_of_pos hp,
    ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.mpr hp).ne') (.inl ENNReal.ofReal_ne_top),
    mul_comm]

end Scaling

end Curvature.Lorentz
