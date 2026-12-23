import Curvature.Sobolev.Coordinates
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Comparison with a fixed positive density

Lemma `st:fd040-2:density-paths`. The measure `ρ dx` lies between the multiples `l dx` and
`h dx` as measures. So all extended norms compare, and the null sets coincide. A path is a
family of Borel arrays on a time set whose increments tend to zero in the norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Coulomb.Window

section General

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [MeasurableSpace E]

/-- A path of Borel fields that is continuous into `Lᵖ(μ)`. -/
structure LpPath (I : Set ℝ) (p : ℝ≥0∞) (μ : Measure α) (V : ℝ → α → E) : Prop where
  borel : ∀ t ∈ I, Measurable (V t)
  finite : ∀ t ∈ I, eLpNorm (V t) p μ < ⊤
  continuous : ∀ t ∈ I, Tendsto (fun s => eLpNorm (V s - V t) p μ) (𝓝[I] t) (𝓝 0)

/-- The supremum of the norms of a path. -/
def pathNorm (I : Set ℝ) (p : ℝ≥0∞) (μ : Measure α) (V : ℝ → α → E) : ℝ≥0∞ :=
  ⨆ t ∈ I, eLpNorm (V t) p μ

variable {I : Set ℝ} {p : ℝ≥0∞} {μ : Measure α} {V : ℝ → α → E}

/-- The classes of a path form a continuous path in the Banach space `Lᵖ(μ)`. -/
theorem lpPath_iff [BorelSpace E] [SecondCountableTopology E] [Fact (1 ≤ p)]
    (hV : ∀ t ∈ I, Measurable (V t)) :
    LpPath I p μ V ↔ ∃ w : ℝ → Lp E p μ, (∀ t ∈ I, w t =ᵐ[μ] V t) ∧ ContinuousOn w I := by
  classical
  constructor
  · intro h
    have hm (t : ℝ) (ht : t ∈ I) : MemLp (V t) p μ :=
      ⟨(hV t ht).aestronglyMeasurable,h.finite t ht⟩
    refine ⟨fun t => if ht : t ∈ I then (hm t ht).toLp else 0,fun t ht => ?_,fun t ht => ?_⟩
    · simp only [dif_pos ht]
      exact (hm t ht).coeFn_toLp
    · rw [ContinuousWithinAt,tendsto_iff_edist_tendsto_0]
      refine (h.continuous t ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [dif_pos ht,dif_pos hs]
      rw [Lp.edist_toLp_toLp]
  · rintro ⟨w,hw,hc⟩
    refine ⟨hV,fun t ht => ?_,fun t ht => ?_⟩
    · rw [← eLpNorm_congr_ae (hw t ht)]
      exact Lp.eLpNorm_lt_top _
    · have h := tendsto_iff_edist_tendsto_0.mp (hc t ht)
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Lp.edist_def]
      exact eLpNorm_congr_ae ((hw s hs).sub (hw t ht))

/-- Two finite comparisons of the norm carry paths over. -/
theorem LpPath.of_le {ν : Measure α} {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : LpPath I p μ V)
    (hn : ∀ f : α → E, eLpNorm f p ν ≤ c * eLpNorm f p μ) : LpPath I p ν V where
  borel := h.borel
  finite t ht := (hn _).trans_lt (ENNReal.mul_lt_top hc.lt_top (h.finite t ht))
  continuous t ht := by
    have hh := ENNReal.Tendsto.const_mul (h.continuous t ht) (Or.inr hc)
    rw [mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => zero_le) fun s => hn _

omit [MeasurableSpace E] in
theorem pathNorm_le {ν : Measure α} {c : ℝ≥0∞}
    (hn : ∀ f : α → E, eLpNorm f p ν ≤ c * eLpNorm f p μ) :
    pathNorm I p ν V ≤ c * pathNorm I p μ V := by
  refine iSup₂_le fun t ht => (hn _).trans ?_
  exact mul_le_mul_right (le_iSup₂ (f := fun t (_ : t ∈ I) => eLpNorm (V t) p μ) t ht) c

end General

variable {E : Type*} [NormedAddCommGroup E] {ρ : Sobolev.Domain 3 → ℝ} {l h : ℝ}

/-- The measure `ρ dx`. -/
def densityMeasure (ρ : Sobolev.Domain 3 → ℝ) : Measure (Sobolev.Domain 3) :=
  volume.withDensity fun x => ENNReal.ofReal (ρ x)

theorem densityMeasure_ge (hl : ∀ x, l ≤ ρ x) :
    ENNReal.ofReal l • (volume : Measure (Sobolev.Domain 3)) ≤ densityMeasure ρ := by
  rw [← withDensity_const]
  exact withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal (hl x))

theorem densityMeasure_le (hh : ∀ x, ρ x ≤ h) :
    densityMeasure ρ ≤ ENNReal.ofReal h • (volume : Measure (Sobolev.Domain 3)) := by
  rw [← withDensity_const]
  exact withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal (hh x))

/-- The two measures have the same null sets. -/
theorem densityMeasure_ae (hl₀ : 0 < l) (hl : ∀ x, l ≤ ρ x) :
    ae (densityMeasure ρ) = ae (volume : Measure (Sobolev.Domain 3)) := by
  refine le_antisymm (withDensity_absolutelyContinuous _ _).ae_le ?_
  have h₁ := (Measure.absolutelyContinuous_of_le (densityMeasure_ge hl)).ae_le
  rwa [Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr hl₀).ne'] at h₁

/-- The comparison at a finite exponent. No measurability of the array is needed. -/
theorem density_norm {p : ℝ≥0∞} (hp : p ≠ ⊤) (hl : ∀ x, l ≤ ρ x) (hh : ∀ x, ρ x ≤ h)
    (V : Sobolev.Domain 3 → E) :
    ENNReal.ofReal l ^ (1 / p.toReal) * eLpNorm V p volume ≤ eLpNorm V p (densityMeasure ρ) ∧
    eLpNorm V p (densityMeasure ρ) ≤ ENNReal.ofReal h ^ (1 / p.toReal) * eLpNorm V p volume := by
  have he (c : ℝ≥0∞) : eLpNorm V p (c • (volume : Measure (Sobolev.Domain 3))) =
      c ^ (1 / p.toReal) * eLpNorm V p volume := by
    rw [eLpNorm_smul_measure_of_ne_top hp,smul_eq_mul,ENNReal.toReal_div,ENNReal.toReal_one]
  rw [← he,← he]
  exact ⟨eLpNorm_mono_measure V (densityMeasure_ge hl),
    eLpNorm_mono_measure V (densityMeasure_le hh)⟩

/-- The essential suprema agree. -/
theorem density_norm_top (hl₀ : 0 < l) (hl : ∀ x, l ≤ ρ x) (V : Sobolev.Domain 3 → E) :
    eLpNorm V ⊤ (densityMeasure ρ) = eLpNorm V ⊤ volume := by
  have he := densityMeasure_ae hl₀ hl
  simp only [eLpNorm_exponent_top]
  refine le_antisymm
    (eLpNormEssSup_mono_measure V (Measure.ae_le_iff_absolutelyContinuous.mp he.le))
    (eLpNormEssSup_mono_measure V (Measure.ae_le_iff_absolutelyContinuous.mp he.ge))

variable [MeasurableSpace E] {I : Set ℝ} {V : ℝ → Sobolev.Domain 3 → E}

/-- Continuity of paths and their norm suprema at a finite exponent. -/
theorem density_path {p : ℝ≥0∞} (hp : p ≠ ⊤) (hl : ∀ x, l ≤ ρ x) (hh : ∀ x, ρ x ≤ h)
    (hV : LpPath I p volume V) :
    LpPath I p (densityMeasure ρ) V ∧
      ENNReal.ofReal l ^ (1 / p.toReal) * pathNorm I p volume V ≤
        pathNorm I p (densityMeasure ρ) V ∧
      pathNorm I p (densityMeasure ρ) V ≤
        ENNReal.ofReal h ^ (1 / p.toReal) * pathNorm I p volume V := by
  have hc (c : ℝ) : ENNReal.ofReal c ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine ⟨hV.of_le (hc h) fun f => (density_norm hp hl hh f).2,?_,
    pathNorm_le fun f => (density_norm hp hl hh f).2⟩
  rw [pathNorm,ENNReal.mul_iSup]
  refine iSup_mono fun t => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_mono fun _ => (density_norm hp hl hh _).1

/-- Continuity of paths and equality of their norm suprema at the infinite exponent. -/
theorem density_path_top (hl₀ : 0 < l) (hl : ∀ x, l ≤ ρ x) (hV : LpPath I ⊤ volume V) :
    LpPath I ⊤ (densityMeasure ρ) V ∧
      pathNorm I ⊤ (densityMeasure ρ) V = pathNorm I ⊤ volume V := by
  refine ⟨hV.of_le (c := 1) ENNReal.one_ne_top fun f => ?_,?_⟩
  · rw [one_mul,density_norm_top hl₀ hl]
  · simp only [pathNorm,density_norm_top hl₀ hl]

end Curvature.Coulomb.Window
