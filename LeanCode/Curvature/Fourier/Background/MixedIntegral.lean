import Curvature.Fourier.Background.Minkowski
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Mixed norms of Bochner kernels

Lemma 4.13 (`st:fm004-1:mixed-integral`). The section integral of the
norm can initially be infinite. We prove finiteness almost everywhere
before identifying its real representative and taking real norms.
-/

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace Curvature.Fourier

variable {X Y B : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Extended integral of the section norms in the outer variable. -/
def mixedSize (μ : Measure X) (ν : Measure Y) (p : ℝ≥0∞) (G : X × Y → B) : ℝ≥0∞ :=
  ∫⁻ y, (∫⁻ x, ‖G (x,y)‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) ∂ν

def sectionSize (ν : Measure Y) (G : X × Y → B) (x : X) : ℝ≥0∞ :=
  ∫⁻ y, ‖G (x,y)‖ₑ ∂ν

omit [NormedSpace ℝ B] in
theorem sectionSize_le {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SFinite ν]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p < ∞) {G : X × Y → B}
    (hG : AEStronglyMeasurable G (μ.prod ν)) :
    eLpNorm (sectionSize ν G) p μ ≤ mixedSize μ ν p G := by
  have hr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hfin.ne hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp).ne' hfin.ne]
  simp only [enorm_eq_self]
  exact lintegral_minkowski hr hG.enorm

/-- Existence almost everywhere, membership of both real-valued lengths and
the vector-valued integral, with the two inequalities and no loss in constant. -/
theorem mixed_integral [CompleteSpace B] {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SFinite ν]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p < ∞) {G : X × Y → B}
    (hG : AEStronglyMeasurable G (μ.prod ν)) (hM : mixedSize μ ν p G < ∞) :
    let w := sectionSize ν G
    let g (x : X) := ∫ y, G (x,y) ∂ν
    AEMeasurable w μ ∧ (∀ᵐ x ∂μ, w x < ∞) ∧
    (∀ᵐ x ∂μ, Integrable (fun y => G (x,y)) ν) ∧
    MemLp g p μ ∧ MemLp (fun x => (w x).toReal) p μ ∧
    eLpNorm g p μ ≤ eLpNorm w p μ ∧ eLpNorm w p μ ≤ mixedSize μ ν p G ∧
    lpNorm g p μ ≤ lpNorm (fun x => (w x).toReal) p μ ∧
      lpNorm (fun x => (w x).toReal) p μ ≤ (mixedSize μ ν p G).toReal := by
  let w := sectionSize ν G
  let g (x : X) := ∫ y, G (x,y) ∂ν
  have hw : AEMeasurable w μ := hG.enorm.lintegral_prod_right'
  have hb : eLpNorm w p μ ≤ mixedSize μ ν p G := sectionSize_le hp hfin hG
  have hn := hb.trans_lt hM
  have hp₀ := (zero_lt_one.trans_le hp).ne'
  have he := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hfin.ne).mp hn
  simp only [enorm_eq_self] at he
  have hwf : ∀ᵐ x ∂μ, w x < ∞ := by
    filter_upwards [ae_lt_top' (hw.pow_const p.toReal) he.ne] with x hx
    by_contra! h
    exact hx.ne (ENNReal.rpow_eq_top_iff.mpr (.inr
      ⟨top_unique h, ENNReal.toReal_pos hp₀ hfin.ne⟩))
  have hi : ∀ᵐ x ∂μ, Integrable (fun y => G (x,y)) ν := by
    filter_upwards [hwf, hG.prodMk_left] with x hx hm
    exact ⟨hm, hasFiniteIntegral_iff_enorm.mpr hx⟩
  have hg : AEStronglyMeasurable g μ := hG.integral_prod_right'
  have hg' : eLpNorm g p μ ≤ eLpNorm w p μ :=
    eLpNorm_mono_enorm fun x => (enorm_integral_le_lintegral_enorm _).trans_eq (enorm_eq_self _).symm
  have hwr := hw.ennreal_toReal.aestronglyMeasurable
  have heq : eLpNorm (fun x => (w x).toReal) p μ = eLpNorm w p μ := by
    refine eLpNorm_congr_enorm_ae ?_
    filter_upwards [hwf] with x hx
    rw [enorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx.ne]
  refine ⟨hw, hwf, hi, ⟨hg, hg'.trans_lt hn⟩, ⟨hwr, heq.trans_lt hn⟩, hg', hb, ?_, ?_⟩
  · rw [← toReal_eLpNorm hg, ← toReal_eLpNorm hwr, heq]
    exact ENNReal.toReal_mono hn.ne hg'
  · rw [← toReal_eLpNorm hwr, heq]
    exact ENNReal.toReal_mono hM.ne hb

end Curvature.Fourier
