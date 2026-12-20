import Curvature.Analysis.FiniteHolder
import Curvature.Wave.Background.Integration

/-!
# Norms of continuous products and restrictions

Lemma 27.4 (`st:xb-029:integral-norms`). The output map of the product
estimate need only be continuous and satisfy the stated numerical bound.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Curvature.Einstein

variable {S E F G : Type*} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : S → E} {g : S → F} {p q r : ℝ≥0∞}

/-- Extended seminorms, including the endpoint at infinity. -/
theorem norm_formulas (μ : Measure S) (f : S → E) :
    (∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → eLpNorm f p μ =
      (∫⁻ s, ‖f s‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)) ∧
    eLpNorm f ∞ μ = essSup (fun s => ‖f s‖ₑ) μ :=
  ⟨fun _ hp h => eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp).ne' h.ne,
    eLpNorm_exponent_top.trans (eLpNormEssSup_eq_essSup_enorm f μ)⟩

/-- Apply the dominated product lemma to a continuous function of both inputs. -/
theorem continuous_product {B : E × F → G} (hB : Continuous B) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u v, ‖B (u, v)‖ ≤ C * ‖u‖ * ‖v‖) (h : p⁻¹ + q⁻¹ = r⁻¹)
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (fun x => B (f x, g x)) r μ ∧
    lpNorm (fun x => B (f x, g x)) r μ ≤ C * lpNorm f p μ * lpNorm g q μ := by
  obtain ⟨hm, _, _, hle⟩ := holder_of_ae_le_mul h hf hg
    (hB.comp_aestronglyMeasurable (hf.1.prodMk hg.1)) hC (.of_forall fun x => hb (f x) (g x))
  exact ⟨hm, by simpa only [Lp.norm_toLp, toReal_eLpNorm hm.1,
    toReal_eLpNorm hf.1, toReal_eLpNorm hg.1] using hle⟩

/-- The null set alternative is kept separate from raising the mass to
a real power, so it applies even for equal exponents. -/
theorem restricted_norms {V : Set S} (hV : μ V < ∞) (h : r ≤ p)
    (hf : MemLp f p (μ.restrict V)) :
    MemLp f r (μ.restrict V) ∧
    (0 < μ V → lpNorm f r (μ.restrict V) ≤
      (μ V).toReal ^ (1 / r.toReal - 1 / p.toReal) * lpNorm f p (μ.restrict V)) ∧
    (μ V = 0 → lpNorm f p (μ.restrict V) = 0 ∧ lpNorm f r (μ.restrict V) = 0) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ μ V) with he | hp
  · rw [Measure.restrict_eq_zero.mpr he.symm]
    simp
  · obtain ⟨hm, hb⟩ := lpNorm_restrict_le_of_le h hp hV hf
    exact ⟨hm, fun _ => hb, fun h₀ => (hp.ne' h₀).elim⟩

/-- Monotone restriction with a possibly infinite limiting integral. -/
theorem increasing_restrictions {V : ℕ → Set S} (hv : ∀ n, MeasurableSet (V n))
    (hi : Monotone V) {g : S → ℝ≥0∞} (hg : Measurable g) (μ : Measure S) :
    Tendsto (fun n => ∫⁻ x in V n, g x ∂μ) atTop (𝓝 (∫⁻ x in ⋃ n, V n, g x ∂μ)) := by
  let f (n : ℕ) := (V n).indicator g
  have hm (n) : Measurable (f n) := hg.indicator (hv n)
  have hmono (x : S) : Monotone (fun n => f n x) := by
    intro m n hmn
    by_cases hx : x ∈ V m
    · simp [f, hx, hi hmn hx]
    · simp [f, hx]
  have he (x : S) : (⨆ n, f n x) = (⋃ n, V n).indicator g x := by
    by_cases hx : x ∈ ⋃ n, V n
    · rw [indicator_of_mem hx]
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      exact le_antisymm (iSup_le fun n => indicator_le_self' (fun _ _ => zero_le) x)
        ((indicator_of_mem hm g).symm.le.trans (le_iSup (fun n => f n x) m))
    · have hnx (n : ℕ) : x ∉ V n := fun h => hx (mem_iUnion_of_mem n h)
      simp [f, hx, hnx]
  have heq := Wave.increasing_integral μ hm hmono
  simp only [he, lintegral_indicator (MeasurableSet.iUnion hv), f,
    lintegral_indicator (hv _)] at heq
  rw [heq]
  exact tendsto_atTop_iSup (fun _ _ h => lintegral_mono_set (hi h))

end Curvature.Einstein
