import Curvature.Fourier.Background.Dominated
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Dominated convergence in L¹ and finite-exponent tails

Part 2, `st:xb-009:dominated-norm`. Eventual omission suffices for the
tails, with no monotonicity of the sets or finiteness of the measure.
The real-radius assertion uses the tail filter directly.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.DominatedNorm

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {f : X → E}

/-- Integrability of the limit and the entire sequence, with convergence
of the L¹ distance. The a.e. sign of the majorant follows from the bound. -/
theorem one {u : ℕ → X → E} {g : X → ℝ}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hg : Integrable g μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ g x) :
    (∀ n, Integrable (u n) μ) ∧ Integrable f μ ∧
      Tendsto (fun n => lpNorm (u n - f) 1 μ) atTop (𝓝 0) := by
  obtain ⟨hi,hf,h⟩ := Fourier.dominated_integration hu ht hg hb
  refine ⟨hi,hf,h.congr' (.of_forall fun n => ?_)⟩
  exact (lpNorm_one_eq_integral_norm ((hi n).sub hf).1).symm

theorem tails {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (hp : 1 ≤ p) (hpt : p < ∞) (hf : MemLp f p μ) {A : ι → Set X}
    (hm : ∀ i, MeasurableSet (A i)) (ht : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∉ A i) :
    (∀ i, MemLp ((A i).indicator f) p μ) ∧
    Tendsto (fun i => eLpNorm ((A i).indicator f) p μ) l (𝓝 0) ∧
    Tendsto (fun i => lpNorm ((A i).indicator f) p μ) l (𝓝 0) := by
  let g := fun x => ‖f x‖ₑ ^ p.toReal
  have hp₀ := (zero_lt_one.trans_le hp).ne'
  have hg : AEMeasurable g μ := hf.1.enorm.pow_const _
  have h := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := μ) (l := l) (F := fun i => (A i).indicator g) (f := fun _ => 0) g
    (.of_forall fun i => hg.indicator (hm i))
    (.of_forall fun _ => .of_forall fun _ => indicator_le_self' (fun _ _ => zero_le) _)
    ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hpt.ne).mp hf.2).ne
    (ht.mono fun _ hx => EventuallyEq.tendsto (hx.mono fun _ hi => indicator_of_notMem hi _))
  simp_rw [lintegral_indicator (hm _),lintegral_zero] at h
  have he : Tendsto (fun i => eLpNorm ((A i).indicator f) p μ) l (𝓝 0) := by
    have hh := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp h
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hp₀ hpt.ne))] at hh
    simp_rw [eLpNorm_indicator_eq_eLpNorm_restrict (hm _),
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hpt.ne]
    exact hh
  refine ⟨fun i => hf.indicator (hm i),he,?_⟩
  simp_rw [← toReal_eLpNorm (hf.indicator (hm _)).1]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he

theorem sequence (hp : 1 ≤ p) (hpt : p < ∞) (hf : MemLp f p μ) {A : ℕ → Set X}
    (hm : ∀ n, MeasurableSet (A n)) (ht : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ A n) :
    Tendsto (fun n => lpNorm ((A n).indicator f) p μ) atTop (𝓝 0) :=
  (tails hp hpt hf hm ht).2.2

section Euclidean
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem euclidean {f : V → E} (hp : 1 ≤ p) (hpt : p < ∞) (hf : MemLp f p volume) :
    Tendsto (fun R : ℝ => lpNorm ({x : V | R < ‖x‖}.indicator f) p volume) atTop (𝓝 0) :=
  (tails hp hpt hf (A := fun R => {x : V | R < ‖x‖})
    (fun _ => measurableSet_lt measurable_const measurable_norm)
    (.of_forall fun x => (eventually_ge_atTop ‖x‖).mono fun _ h => h.not_gt)).2.2

theorem completed {f : V → E} (hp : 1 ≤ p) (hpt : p < ∞)
    (hf : MemLp (α := NullMeasurableSpace V volume) f p volume.completion) :
    Tendsto (fun R : ℝ => lpNorm (α := NullMeasurableSpace V volume)
      ({x : V | R < ‖x‖}.indicator f) p volume.completion) atTop (𝓝 0) := by
  have hm (R : ℝ) : MeasurableSet (α := NullMeasurableSpace V volume) {x : V | R < ‖x‖} :=
    (show MeasurableSet {x : V | R < ‖x‖} from
      measurableSet_lt measurable_const measurable_norm).nullMeasurableSet
  have he (x : V) : ∀ᶠ R : ℝ in atTop, x ∉ {y : V | R < ‖y‖} :=
    (eventually_ge_atTop ‖x‖).mono fun _ h => h.not_gt
  exact (tails (X := NullMeasurableSpace V volume) hp hpt hf
    (A := fun R => {x : V | R < ‖x‖}) hm (.of_forall he)).2.2

end Euclidean
end Curvature.DominatedNorm
