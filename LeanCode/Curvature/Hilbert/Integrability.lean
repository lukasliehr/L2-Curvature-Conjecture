import Curvature.Hilbert.Conventions

/-!
# Power level sets and Hölder on classes

Lemmas 6.3 and 6.4. The level set is strict, and the bound in real
numbers is deduced only after showing that the level set has finite mass.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace Curvature.Hilbert

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- `st:xb-006:holder-classes`. The real class bound for a pointwise dominated output. -/
theorem holder_classes {W : Type*} [NormedAddCommGroup W] [SecondCountableTopology W]
    [MeasurableSpace W] [BorelSpace W] {w : X → W} {f g : X → ℝ} {p q r : ℝ≥0∞}
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hf : MemLp f p μ) (hg : MemLp g q μ)
    (hw : Measurable w) (h : ∀ᵐ x ∂μ, ‖w x‖ ≤ |f x * g x|) :
    ∃ hwr : MemLp w r μ, ‖hwr.toLp w‖ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  obtain ⟨hm, _, _, hn⟩ := holder_of_ae_le_mul hpqr hf hg hw.aestronglyMeasurable
    (c := 1) zero_le_one (by simpa only [Real.norm_eq_abs, abs_mul, one_mul] using h)
  exact ⟨hm, by simpa only [one_mul] using hn⟩

theorem scalar_product {f g : X → ℝ} {p q r : ℝ≥0∞}
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hf : MemLp f p μ) (hg : MemLp g q μ)
    (hf' : Measurable f) (hg' : Measurable g) :
    ∃ hfg : MemLp (fun x => f x * g x) r μ,
      ‖hfg.toLp _‖ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ :=
  holder_classes hpqr hf hg (hf'.mul hg') (.of_forall fun _ => le_rfl)

/-- `st:xb-006:power-level-set`. The comparison only uses positivity of
the input on the strict level set itself. -/
theorem power_level_set {u : X → ℝ} {a p : ℝ}
    (hu : Measurable u) (ha : 0 < a) (hp : 1 ≤ p) :
    let I := ∫⁻ x, ENNReal.ofReal (u x ^ p) ∂μ
    let B := {x | a < u x}
    ENNReal.ofReal (a ^ p) * μ B ≤ I ∧
      (I < ∞ → μ B < ∞ ∧ a ^ p * (μ B).toReal ≤ I.toReal) := by
  let v (x : X) := ENNReal.ofReal (u x ^ p)
  let c := ENNReal.ofReal (a ^ p)
  have hp' := zero_lt_one.trans_le hp
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha p)
  have measurable_v : Measurable v :=
    ((Real.continuous_rpow_const hp'.le).measurable.comp hu).ennreal_ofReal
  have hsub : {x | a < u x} ⊆ {x | c ≤ v x} :=
    fun _ hx => ENNReal.ofReal_le_ofReal (Real.rpow_lt_rpow ha.le hx hp').le
  have he := (mul_le_mul_right (measure_mono (μ := μ) hsub) c).trans
    (mul_meas_ge_le_lintegral measurable_v c)
  refine ⟨he, fun hfin => ⟨?_, ?_⟩⟩
  · by_contra! h
    have H := he.trans_lt hfin
    rw [top_unique h, ENNReal.mul_top hc.ne'] at H
    exact lt_irrefl _ H
  · have h := ENNReal.toReal_mono hfin.ne he
    simpa only [ENNReal.toReal_mul, c, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos ha p).le] using h

end Curvature.Hilbert
