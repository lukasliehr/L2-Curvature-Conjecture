import Curvature.Hilbert.Truncation.PositivePart
import Curvature.Hilbert.Truncation.GraphLimit
import Curvature.Hilbert.EnergyClosure.Space

/-!
# Strict truncations in the homogeneous energy space

Lemma 6.13, `sc:hilbert:truncation`. Shift the threshold by one smoothing
width before composing a test. Even on the level set itself, the
derivatives of the compositions then eventually vanish almost everywhere.
Both limits use the same test sequence.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Hilbert

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {T : Submodule ℝ (X → ℝ)} {D : T →ₗ[ℝ] (X → E)}
    {u : X → ℝ} {b : X → E} {c : ℝ}

namespace Truncation

private def approx (c ε : ℝ) := smoothPositivePart (c+ε) ε

private theorem abs_bound (hc : 0 ≤ c) (s : ℝ) : max (s-c) 0 ≤ ‖s‖ := by
  rw [Real.norm_eq_abs]
  exact max_le ((sub_le_self s hc).trans (le_abs_self _)) (abs_nonneg _)

private theorem error_bound (hc : 0 ≤ c) {ε : ℝ} (he : 0 < ε) (s : ℝ) :
    ‖approx c ε s - max (s-c) 0‖ ≤ min (2*ε) ‖s‖ := by
  obtain ⟨hl,hu,hd⟩ := smoothPositivePart.bounds he (c+ε) s
  have hh : max (s-(c+ε)) 0 ≤ max (s-c) 0 := max_le_max (by linarith) le_rfl
  have hx : max (s-c) 0 ≤ max (s-(c+ε)) 0 + ε := by
    exact max_le (by linarith [le_max_left (s-(c+ε)) 0])
      (by linarith [le_max_right (s-(c+ε)) 0])
  rw [approx, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hu.trans hh))]
  exact le_min (by linarith) (by linarith [abs_bound hc s])

variable {t : ℕ → X → ℝ} {ε : ℕ → ℝ}

private theorem values (hu : MemLp u 6 μ) (hc : 0 ≤ c)
    (ht : ∀ n, MemLp (t n) 6 μ) (he : ∀ n, 0 < ε n) (hl : Tendsto ε atTop (𝓝 0))
    (hv : Tendsto (fun n => eLpNorm (t n - u) 6 μ) atTop (𝓝 0)) :
    MemLp (fun x => max (u x - c) 0) 6 μ ∧
      Tendsto (fun n => eLpNorm ((approx c (ε n) ∘ t n) - (fun x => max (u x - c) 0)) 6 μ)
        atTop (𝓝 0) := by
  let w := fun x => max (u x - c) 0
  have hm : AEStronglyMeasurable w μ :=
    (show Continuous (fun s : ℝ => max (s-c) 0) by fun_prop).comp_aestronglyMeasurable hu.1
  have hw : MemLp w 6 μ := hu.of_le hm (.of_forall fun x => by
    rw [show w x = _ from rfl, Real.norm_of_nonneg (le_max_right _ _)]
    exact abs_bound hc _)
  have ha (n) : Continuous (approx c (ε n)) := (smoothPositivePart.smooth _ _).continuous
  refine ⟨hw, combine (v := fun n => approx c (ε n) ∘ u) (by norm_num)
    (fun n => (ha n).comp_aestronglyMeasurable (ht n).1)
    (fun n => (ha n).comp_aestronglyMeasurable hu.1) hm hv ?_ ?_⟩
  · intro n
    exact eLpNorm_mono fun x => smoothPositivePart.contraction _ _ _ _
  · refine dominated_zero (by norm_num) (by simp) hu
      (fun n => ((ha n).comp_aestronglyMeasurable hu.1).sub hm)
      (fun n x => (error_bound hc (he n) (u x)).trans (min_le_right _ _)) ?_
    have hlim := hl.const_mul 2
    rw [mul_zero] at hlim
    refine .of_forall fun x => tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => norm_nonneg _)
      (fun n => (error_bound hc (he n) (u x)).trans (min_le_left _ _))

omit [MeasurableSpace X] in
private theorem strict_limit (c : ℝ) (he : ∀ n, 0 < ε n) (hl : Tendsto ε atTop (𝓝 0))
    {x : X} (hx : ∀ᶠ n in atTop, |t n x - u x| < ε n) (b : X → E) :
    ∀ᶠ n in atTop, deriv (approx c (ε n)) (t n x) • b x = {y | c < u y}.indicator b x := by
  by_cases h : c < u x
  · filter_upwards [hx, hl.eventually_lt_const (show 0 < (u x - c) / 3 by linarith)] with n hn hn'
    rw [indicator_of_mem (show x ∈ {y | c < u y} from h), approx,
      smoothPositivePart.deriv_one (he n) (by linarith [(abs_lt.mp hn).1]), one_smul]
  · filter_upwards [hx] with n hn
    rw [indicator_of_notMem (show x ∉ {y | c < u y} from h), approx,
      smoothPositivePart.deriv_zero (he n) (by linarith [(abs_lt.mp hn).2]), zero_smul]

private theorem differentials {d : ℕ → X → E} (hu : MemLp u 6 μ) (hb : MemLp b 2 μ) (c : ℝ)
    (ht : ∀ n, MemLp (t n) 6 μ) (hd : ∀ n, MemLp (d n) 2 μ)
    (he : ∀ n, 0 < ε n) (hl : Tendsto ε atTop (𝓝 0))
    (ha : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, |t n x - u x| < ε n)
    (hv : Tendsto (fun n => eLpNorm (d n - b) 2 μ) atTop (𝓝 0)) :
    MemLp ({y | c < u y}.indicator b) 2 μ ∧
      Tendsto (fun n => eLpNorm ((fun x => deriv (approx c (ε n)) (t n x) • d n x) -
        {y | c < u y}.indicator b) 2 μ) atTop (𝓝 0) := by
  let s := {y | c < u y}
  let a := fun n x => deriv (approx c (ε n)) (t n x)
  have hs : NullMeasurableSet s μ := nullMeasurableSet_lt aemeasurable_const hu.1.aemeasurable
  have hI : MemLp (s.indicator b) 2 μ :=
    hb.of_le (hb.1.indicator₀ hs) (.of_forall (norm_indicator_le_norm_self b))
  have hm (n) : AEStronglyMeasurable (a n) μ :=
    (contDiff_infty_iff_deriv.mp (smoothPositivePart.smooth _ _)).2.continuous.comp_aestronglyMeasurable
      (ht n).1
  have hr (n x) : a n x ∈ Icc (0:ℝ) 1 := smoothPositivePart.deriv_range _ _ _
  have hn (n x) : ‖a n x‖ ≤ 1 := (Real.norm_of_nonneg (hr n x).1).trans_le (hr n x).2
  refine ⟨hI, combine (v := fun n => a n • b) (by norm_num)
    (fun n => (hm n).smul (hd n).1) (fun n => (hm n).smul hb.1) hI.1 hv ?_ ?_⟩
  · intro n
    refine eLpNorm_mono fun x => ?_
    change ‖a n x • d n x - a n x • b x‖ ≤ ‖d n x - b x‖
    rw [← smul_sub, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hn n x)
  · refine dominated_zero (by norm_num) (by simp) hb
      (fun n => ((hm n).smul hb.1).sub hI.1) ?_ ?_
    · intro n x
      change ‖a n x • b x - s.indicator b x‖ ≤ ‖b x‖
      by_cases hx : x ∈ s
      · have he : (a n x - 1) • b x = a n x • b x - b x := by rw [sub_smul, one_smul]
        rw [indicator_of_mem hx, ← he, norm_smul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hr n x).2)]
        linarith [(hr n x).1]
      · rw [indicator_of_notMem hx, sub_zero, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hn n x)
    · filter_upwards [ha] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [strict_limit c he hl hx b] with n hn using (sub_eq_zero.mpr hn).symm

theorem positive (h : EnergyGraph μ T D u b) (ht : ChainTests μ T D) (hc : 0 ≤ c) :
    EnergyGraph μ T D (fun x => max (u x - c) 0) ({x | c < u x}.indicator b) := by
  obtain ⟨t,ε,he,hl,hv,hd,ha⟩ := sequence h ht
  have hψ (n) : ContDiff ℝ ∞ (approx c (ε n)) := smoothPositivePart.smooth _ _
  have hz (n) : approx c (ε n) 0 = 0 :=
    smoothPositivePart.zero_of_le (he n) (add_nonneg hc (he n).le)
  choose s hs hds using fun n => ht.chain (t n) (approx c (ε n)) (hψ n) (hz n)
  obtain ⟨hm,hlim⟩ := values h.value hc (fun n => ht.value (t n)) he hl hv
  obtain ⟨hm',hlim'⟩ := differentials h.value h.differential c (fun n => ht.value (t n))
    (fun n => ht.differential (t n)) he hl ha hd
  refine ⟨hm,hm',s,hlim.congr fun n => ?_,hlim'.congr fun n => ?_⟩
  · rw [hs]
  · exact eLpNorm_congr_ae ((hds n).symm.sub EventuallyEq.rfl)

end Truncation

theorem EnergyGraph.truncation (h : EnergyGraph μ T D u b) (ht : ChainTests μ T D) (hc : 0 ≤ c) :
    EnergyGraph μ T D (fun x => min (u x) 0) ({x | u x < 0}.indicator b) ∧
      EnergyGraph μ T D (fun x => max (u x - c) 0) ({x | c < u x}.indicator b) := by
  refine ⟨?_, Truncation.positive h ht hc⟩
  have hn := (Truncation.positive h.neg ht le_rfl).neg
  refine hn.congr (.of_forall fun x => ?_) (.of_forall fun x => ?_)
  · simp only [Pi.neg_apply, sub_zero]
    rcases le_total (u x) 0 with hx | hx
    · rw [min_eq_left hx, max_eq_left (neg_nonneg.mpr hx), neg_neg]
    · rw [min_eq_right hx, max_eq_right (neg_nonpos.mpr hx), neg_zero]
  · simp only [Pi.neg_apply, neg_pos]
    by_cases hx : u x < 0 <;> simp [hx]

/-- Energy-space form for any representatives of the value and the
differential. Both indicators are strict, including when c is zero. -/
theorem EnergySpace.truncation {S : ℝ} {data : EnergyData μ T D S}
    (w : EnergySpace data) (hu : ⇑w.value =ᵐ[μ] u) (hb : ⇑w.differential =ᵐ[μ] b)
    (hc : 0 ≤ c) :
    (∃ v : EnergySpace data, ⇑v.value =ᵐ[μ] (fun x => min (u x) 0) ∧
      ⇑v.differential =ᵐ[μ] {x | u x < 0}.indicator b) ∧
    (∃ v : EnergySpace data, ⇑v.value =ᵐ[μ] (fun x => max (u x - c) 0) ∧
      ⇑v.differential =ᵐ[μ] {x | c < u x}.indicator b) := by
  obtain ⟨h₁,h₂⟩ := (w.graph.congr hu hb).truncation data.tests hc
  exact ⟨(graph_iff data).mp h₁, (graph_iff data).mp h₂⟩

end Curvature.Hilbert
