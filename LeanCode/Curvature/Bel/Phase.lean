import Curvature.Bel.Phase.Densities

/-!
# Optical faces in comparison charts

Lemma 19.39 (`st:fd021-1:phase`). The time-preserving level charts,
including their relative sides, are `Patch.image_level`. The two
measure formulas are `measure_chart` and `Patch.area_chart`. The
countable assembly `disintegrate` retains the full time domain.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Phase

variable {R : Region} (P : Phase R)

/-- An adapted ambient diffeomorphism and the exact part of the zero
slice in the original chart. This also applies at a terminal point. -/
theorem chart_at (v : ℝ) {p : ChartPoint} (hp : p ∈ P.level v) :
    ∃ C : Patch P v, p ∈ C.e.target ∧
      C.X '' {y ∈ C.Y | R.relative = true → y.1 ≤ R.final} = P.level v ∩ C.e.target ∧
      ∀ y ∈ C.Y, (C.X y).1 = y.1 := by
  obtain ⟨C,hc⟩ := P.patch_at v ((P.level_eq v).le hp).1
  exact ⟨C,hc,C.image_level,fun _ hy => C.X_time hy⟩

theorem measure_restrict (v : ℝ) : (P.measure v).restrict (P.level v) = P.measure v := by
  have hm := P.measurable_level v
  have hz : MeasurableSet (P.ambient v).Z := by
    let V := P.domain ∩ P.defining v ⁻¹' ({0} : Set ℝ)ᶜ
    have ho : IsOpen V := (P.defining_smooth v).continuousOn.isOpen_inter_preimage
      P.domain_open isClosed_singleton.isOpen_compl
    have he : (P.ambient v).Z = P.domain \ V := by
      ext x
      exact and_congr_right (fun hx => by
        change x ∈ P.domain at hx
        simp [V,hx,ambient])
    rw [he]; exact P.domain_open.measurableSet.diff ho.measurableSet
  rw [measure,restrict_withDensity hm,Measure.restrict_restrict_of_subset
    (show P.level v ⊆ R.O from fun _ hx => hx.1),
    P.level_eq,inter_comm,← Measure.restrict_restrict (measurable_O R),
    restrict_sigma _ hz Subset.rfl]

/-- A Borel function on the subspace has a Borel ambient representative
vanishing off the level. Infinite values are allowed. -/
theorem level_integral (v : ℝ) {f : P.level v → ℝ≥0∞} (hf : Measurable f) :
    ∃ F : ChartPoint → ℝ≥0∞, Measurable F ∧ (∀ p : P.level v, F p = f p) ∧
      (∀ p ∉ P.level v, F p = 0) ∧
      Measurable (fun t => ∫⁻ p, F p * ENNReal.ofReal (R.n p) ∂P.area t v) ∧
      (∫⁻ p, F p ∂P.measure v) =
        ∫⁻ t, ∫⁻ p, F p * ENNReal.ofReal (R.n p) ∂P.area t v := by
  obtain ⟨F,hF,he,hz⟩ := Boundary.extend_chart (P.measurable_level v) hf
  exact ⟨F,hF,he,hz,P.disintegrate v hF⟩

end Curvature.Bel.Phase
