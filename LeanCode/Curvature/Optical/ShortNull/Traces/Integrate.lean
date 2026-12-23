import Curvature.Optical.ShortNull.Slab.Norms

/-!
# Integration of a uniform section bound

Lemma `st:fd145-1:face-from-section`. The null measure of a short slab disintegrates into the
section areas with the lapse as weight. The lapse is at most one on the slab and the time
interval has mass `s - r ≤ 1`, so a bound of the `L^p` norms on all sections integrates to the
same bound on the face. The function need not be nonnegative or Borel.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull.Slab
open Heat.Plane (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    {r s D : ℝ} (S : Slab I g t r s D) [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {F : Type*} [NormedAddCommGroup F] {W : M → F}

/-- The section area is carried by the section, on which the time function is constant. -/
theorem areaAt_support {τ : ℝ} (hτ : τ ∈ Icc r s) : ∀ᵐ q ∂S.areaAt τ, q ∈ S.cross τ := by
  rw [S.areaAt_eq hτ]
  exact measure_eq_zero_iff_ae_notMem.mp (S.chart hτ).area_carrier.1 |>.mono
    fun _ h => not_not.mp h

/-- The integrated bound for the length of any field and any finite positive exponent. The
section bound may be infinite. No measurability is needed since the integral over the face
is attained by a measurable minorant. -/
theorem face_le {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {B : ℝ≥0∞}
    (hB : ∀ τ ∈ Icc r s, eLpNorm W p (S.areaAt τ) ≤ B) :
    eLpNorm W p S.nullMeasure ≤ ENNReal.ofReal ((s-r) ^ (1/p.toReal)) * B := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hl : 0 < s - r := sub_pos.mpr S.lt
  obtain ⟨f,hf,hf',he⟩ := exists_measurable_le_lintegral_eq S.nullMeasure
    fun q => ‖W q‖ₑ ^ p.toReal
  have hs (τ : ℝ) (hτ : τ ∈ Icc r s) :
      ∫⁻ q, ENNReal.ofReal (lapse I g t q) * f q ∂S.areaAt τ ≤ B ^ p.toReal := by
    refine (lintegral_mono_ae (g := fun q => ‖W q‖ₑ ^ p.toReal) ?_).trans ?_
    · filter_upwards [S.areaAt_support hτ] with q hq
      exact (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr
        (S.lapse_le q (S.time_mem hq.1)))).trans (hf' q)
    · have h := hB τ hτ
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',one_div,ENNReal.rpow_inv_le_iff hq] at h
      exact h
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',one_div,ENNReal.rpow_inv_le_iff hq,he,
    S.lintegral_null_sections hf,ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  refine (setLIntegral_mono' measurableSet_Icc hs).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Icc,mul_comm,ENNReal.ofReal_rpow_of_nonneg (by positivity)
    hq.le,← Real.rpow_mul hl.le,inv_mul_cancel₀ hq.ne',Real.rpow_one]

/-- The interval length only improves the bound. -/
theorem face_uniform {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {B : ℝ≥0∞}
    (hB : ∀ τ ∈ Icc r s, eLpNorm W p (S.areaAt τ) ≤ B) : eLpNorm W p S.nullMeasure ≤ B := by
  refine (S.face_le hp hp' hB).trans (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr ?_))
  exact Real.rpow_le_one (sub_pos.mpr S.lt).le S.short (by positivity)

/-- Lemma `st:fd145-1:face-from-section`. -/
theorem face_from_section {W : M → ℝ} {p : ℝ} (hp : 1 ≤ p) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ τ ∈ Icc r s, eLpNorm W (ENNReal.ofReal p) (S.areaAt τ) ≤ ENNReal.ofReal B) :
    eLpNorm W (ENNReal.ofReal p) S.nullMeasure ≤ ENNReal.ofReal ((s-r) ^ (1/p) * B) ∧
      (s-r) ^ (1/p) * B ≤ B := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hl : 0 < s - r := sub_pos.mpr S.lt
  have h := S.face_le (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top hB
  rw [ENNReal.toReal_ofReal hp₀.le,← ENNReal.ofReal_mul (by positivity)] at h
  exact ⟨h,mul_le_of_le_one_left hB₀ (Real.rpow_le_one hl.le S.short (by positivity))⟩

end Curvature.Optical.ShortNull.Slab
