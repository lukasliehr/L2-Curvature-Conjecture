import Curvature.Registration.Family.Energy.Absorb
import Curvature.ScalarRegion.Energy

/-!
# Extended strip energy from the compact cut

Lemma 130.7 (`st:fm195-2:strip-energy`). Convert to real numbers only
for quantities proved finite on the compact cut. The full graph input
can be infinite, and is introduced after returning to extended order.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Registration.Family.Energy
open ScalarRegion

variable {C' M Λ η : ℝ}

theorem bound_real (C' M : ℝ) (hη : 0 < η) (E F : ℝ≥0∞)
    (he : E < ⊤) (hf : F < ⊤) :
    bound C' M η E F < ⊤ ∧ (bound C' M η E F).toReal =
      coefficient C' M * (4*π*η*F.toReal + η^2*E.toReal) := by
  have h₁ := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := 4*π*η)) hf
  have h₂ := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := η^2)) he
  refine ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨h₁,h₂⟩),?_⟩
  rw [bound,ENNReal.toReal_mul,ENNReal.toReal_ofReal (coefficient_pos _ _).le,
    ENNReal.toReal_add h₁.ne h₂.ne,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (sq_nonneg _)]

private theorem return_to_extended {X Y : ℝ≥0∞} (hM : 1 ≤ M)
    (hx : X < ⊤) (hy : Y < ⊤) (h : X.toReal ≤ M * Y.toReal) :
    X ≤ ENNReal.ofReal M * Y := by
  have hr := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_toReal hx.ne,ENNReal.ofReal_mul (by linarith),
    ENNReal.ofReal_toReal hy.ne] at hr

theorem estimate (hΛ : 1 ≤ Λ) (hM : 1 ≤ M) (hη : η ∈ Ioc (0:ℝ) (threshold C' M))
    {R : CutData} (F : Frame R) {K : Type*} [Fintype K] (Z : Field R K)
    {ι : Type*} (H : ι → Optical R R.last) (ht : R.tilt = Λ)
    (ha : F.Aacc ≤ ENNReal.ofReal (C'*η)) (hC : 1 ≤ C')
    (hk : ∀ j, F.Kj Z j ≤ bound C' M η (F.E Z) (F.flux Z H)) :
    F.G₁ Z < ⊤ ∧ F.E Z < ⊤ ∧ F.flux Z H < ⊤ ∧ Z.V < ⊤ ∧
    Z.V ≤ ENNReal.ofReal (factor Λ) * (Z.fullI + F.E Z) ∧
    F.E Z + F.flux Z H ≤ ENNReal.ofReal (factor Λ) * (Z.fullI + F.G₁ Z) := by
  obtain ⟨hi,hv,he,hf,hg,_,_,hv',he'⟩ := cut_energy F Z H
  rw [ht] at hv' he'
  have ha' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  have hp := hη.1
  have hc : 0 < C' := zero_lt_one.trans_le hC
  rw [ENNReal.toReal_ofReal (by positivity)] at ha'
  obtain ⟨hb,hb'⟩ := bound_real C' M hp _ _ he hf
  have hk' (j) := (ENNReal.toReal_mono hb.ne (hk j)).trans_eq hb'
  have hfac := (choices hM C' Λ).2
  have hV := absorb_value hΛ ENNReal.toReal_nonneg ENNReal.toReal_nonneg hv'
  have hE := absorb_energy hΛ hM hη ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ha' hk' he'
  refine ⟨hg,he,hf,hv,?_,?_⟩
  · rw [← ENNReal.toReal_add hi.ne he.ne] at hV
    exact (return_to_extended hfac hv (ENNReal.add_lt_top.mpr ⟨hi,he⟩) hV).trans
      (mul_le_mul_right (add_le_add_left Z.I_le_fullI _) _)
  · rw [← ENNReal.toReal_add he.ne hf.ne,← ENNReal.toReal_add hi.ne hg.ne] at hE
    exact (return_to_extended hfac (ENNReal.add_lt_top.mpr ⟨he,hf⟩)
      (ENNReal.add_lt_top.mpr ⟨hi,hg⟩) hE).trans
      (mul_le_mul_right (add_le_add_left Z.I_le_fullI _) _)

end Curvature.Registration.Family.Energy
