import Curvature.Hilbert.EnergyGraph
import Curvature.Measure.NormSubsequence
import Curvature.Hilbert.Background

/-!
# An approximation sequence that resolves strict levels

For `sc:hilbert:truncation`, give each scalar error of size a the
width √a + 1/(n+1). The scaled errors have sixth norms at most this
width. After taking one subsequence they converge to zero pointwise
almost everywhere, while the two original norm limits are unchanged.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Hilbert.Truncation

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}

/-- Norm convergence by domination for arbitrary finite positive exponents. -/
theorem dominated_zero {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ⊤)
    {f : ℕ → X → E} {g : X → E} (hg : MemLp g p μ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hb : ∀ n x, ‖f n x‖ ≤ ‖g x‖)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0) := by
  have hp' := ENNReal.toReal_pos hp hpt
  have hi := tendsto_lintegral_of_dominated_convergence' (μ := μ)
    (F := fun n x => ‖f n x‖ₑ ^ p.toReal) (f := fun _ => 0)
    (fun x => ‖g x‖ₑ ^ p.toReal) (fun n => (hf n).enorm.pow_const _)
    (fun n => .of_forall fun x => ENNReal.rpow_le_rpow
      (enorm_le_iff_norm_le.mpr (hb n x)) hp'.le)
    ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp hpt).mp hg.2).ne
    (ht.mono fun x hx => by
      simpa only [Function.comp_def, enorm_zero, ENNReal.zero_rpow_of_pos hp'] using
        (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp
          (continuous_enorm.continuousAt.tendsto.comp hx))
  rw [lintegral_zero] at hi
  have hr := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp hi
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at hr
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hpt]
  exact hr

/-- Split the error into a term bounded by the known norm error and
a dominated term converging pointwise to zero. -/
theorem combine {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f v : ℕ → X → E} {u : X → E} {δ : ℕ → ℝ≥0∞}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ)
    (hu : AEStronglyMeasurable u μ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hfv : ∀ n, eLpNorm (f n - v n) p μ ≤ δ n)
    (hvu : Tendsto (fun n => eLpNorm (v n - u) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n - u) p μ) atTop (𝓝 0) := by
  have h := hδ.add hvu
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => ?_
  have hi := eLpNorm_add_le ((hf n).sub (hv n)) ((hv n).sub hu) hp
  rw [sub_add_sub_cancel] at hi
  exact hi.trans (add_le_add (hfv n) le_rfl)

variable [NormedSpace ℝ E] {T : Submodule ℝ (X → ℝ)} {D : T →ₗ[ℝ] (X → E)}
    {u : X → ℝ} {b : X → E}

theorem sequence (h : EnergyGraph μ T D u b) (ht : ChainTests μ T D) :
    ∃ (t : ℕ → T) (ε : ℕ → ℝ), (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((t n).val - u) 6 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (D (t n) - b) 2 μ) atTop (𝓝 0) ∧
      ∀ᵐ x ∂μ, ∀ᶠ n in atTop, |(t n).val x - u x| < ε n := by
  obtain ⟨t,hv,hd⟩ := h.approx
  let a := fun n => (eLpNorm ((t n).val - u) 6 μ).toReal
  let ε := fun n : ℕ => Real.sqrt (a n) + 1 / (n+1)
  have he (n) : 0 < ε n := by unfold ε; positivity
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero] using! (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hv
  have hl : Tendsto ε atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_add] using ha.sqrt.add tendsto_one_div_add_atTop_nhds_zero_nat
  let v (n) := (ε n)⁻¹ • ((t n).val - u)
  have hm (n) : MemLp (v n) 6 μ := ((ht.value (t n)).sub h.value).const_smul _
  have hs : Tendsto (fun n => (eLpNorm (v n - 0) 6 μ).toReal) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => ENNReal.toReal_nonneg) fun n => ?_
    have he' := he n
    rw [sub_zero, show v n = _ from rfl, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm,
      Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ he']
    change a n ≤ ε n * ε n
    have han : 0 ≤ a n := ENNReal.toReal_nonneg
    have hh : Real.sqrt (a n) ≤ ε n := le_add_of_nonneg_right (by positivity)
    exact (Real.mul_self_sqrt han).symm.le.trans (mul_self_le_mul_self (Real.sqrt_nonneg _) hh)
  obtain ⟨σ,hσ,hlim⟩ := norm_subsequence (by norm_num) hm MemLp.zero hs
  refine ⟨t ∘ σ, ε ∘ σ, fun n => he (σ n), hl.comp hσ.tendsto_atTop,
    hv.comp hσ.tendsto_atTop, hd.comp hσ.tendsto_atTop, ?_⟩
  filter_upwards [hlim] with x hx
  filter_upwards [Metric.tendsto_nhds.mp hx 1 zero_lt_one] with n hn
  change dist ((ε (σ n))⁻¹ * ((t (σ n)).val x - u x)) 0 < 1 at hn
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr (he _)), inv_mul_lt_iff₀ (he _),
    mul_one] at hn
  exact hn

end Curvature.Hilbert.Truncation
