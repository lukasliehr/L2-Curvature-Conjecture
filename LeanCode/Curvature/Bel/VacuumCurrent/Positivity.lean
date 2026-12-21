import Curvature.Bel.VacuumCurrent.Expression
import Curvature.Bel.Causal

/-!
# Positivity of the current in chart coordinates

Lemma 19.47 (`st:fd021-1:vacuum-current`). The observer frame
calculation uses the forward sign relative to the given unit normal.
-/

open Module
noncomputable section

namespace Curvature.Bel.Region
open DivCurl

variable (R : Region)

theorem P_nonneg (p : ChartPoint) (hp : p ∈ R.O) (X : ChartPoint) (hx : R.futureCausal p X) :
    0 ≤ R.P p X := by
  obtain ⟨e,he,ht,ho⟩ := R.adapted hp
  have hw := R.curvature_weyl hp
  have hc := Q_components hw he ho
  rw [entries_leftDual he ho,(hw.entries he).dual_blocks.1] at hc
  rw [← R.bel_eq hp] at hc
  let A := WeylArray.E (entries e (R.curvature p))
  let D := WeylArray.H (entries e (R.curvature p))
  have hq (i : Slot) : R.P p (e i) = entries e (R.bel p) 0 0 0 i := by
    rw [R.P_apply,entries_apply,ht,(R.bel_pairs hp).first (e i),
      (R.bel_pairs hp).exchange]
  have h₀ : e.repr X 0 = -R.g p X (R.T p) := by
    rw [← he.ortho.coord,Observer.form_apply,ht]
    simp only [LinearEquiv.coe_coe,R.flat_apply,R.unit _ hp]
    ring
  have hs : arrayNorm (spatialCoords e X) ≤ e.repr X 0 := by
    apply le_of_sq_le_sq _ (by rw [h₀]; exact neg_nonneg.mpr hx.2.2.le)
    have h := he.ortho.squared X
    rw [Observer.form_apply,ht,WeylArray.sum_slots,h₀] at h
    simp only [LinearEquiv.coe_coe,R.flat_apply] at h
    rw [h₀]
    simp only [arrayNorm_sq,spatialCoords]
    linarith only [h,hx.2.1]
  have h₁ := mul_le_mul_of_nonneg_right hs (energy_nonneg A D)
  have h₂ := (abs_le.mp (dot_flux (spatialCoords e X) A D)).1
  conv_rhs => rw [← e.sum_repr X]
  rw [map_sum,WeylArray.sum_slots]
  simp only [map_smul,smul_eq_mul,hq,hc.1,hc.2.1]
  change 0 ≤ e.repr X 0 * energy A D + ∑ i, spatialCoords e X i * flux A D i
  linarith only [h₁,h₂]

end Curvature.Bel.Region
