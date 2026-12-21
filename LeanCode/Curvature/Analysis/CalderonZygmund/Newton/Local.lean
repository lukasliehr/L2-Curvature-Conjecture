import Curvature.Analysis.CalderonZygmund.Classical
import Curvature.Analysis.RadialCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Local integrability and radial cutoffs

For Proposition 11.17 (`sc:cz:newton`), use the same radial cutoff
on each shrinking ball. The uniform derivative bound by the
reciprocal radius will provide an integrable majorant at the origin.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

open RadialCutoff (c₀ η)
open Extension.Ball.Density (D₁)

theorem ae_ne_origin : ∀ᵐ x : X ∂volume, x ≠ 0 :=
  measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0:X))

theorem dim : Module.finrank ℝ X = 3 := finrank_euclideanSpace_fin

theorem N_local : LocallyIntegrable N volume := by
  refine locallyIntegrable_of_norm_le_rpow (by rw [dim]; norm_num)
    (α := 1) (C := (4*π)⁻¹) (by rw [dim]; norm_num) ?_ N_measurable.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,N_abs,Real.rpow_neg_one]

def invSquare (x : X) := (‖x‖^2)⁻¹

theorem invSquare_local : LocallyIntegrable invSquare volume := by
  refine locallyIntegrable_of_norm_le_rpow (by rw [dim]; norm_num)
    (α := 2) (C := 1) (by rw [dim]; norm_num) ?_ (by unfold invSquare; fun_prop)
  filter_upwards with x
  rw [invSquare,Real.norm_of_nonneg (by positivity),Real.rpow_neg (norm_nonneg _),
    Real.rpow_two,one_mul]

theorem G_local (i : Fin 3) : LocallyIntegrable (G i) volume := by
  refine locallyIntegrable_of_norm_le_rpow (by rw [dim]; norm_num)
    (α := 2) (C := (4*π)⁻¹) (by rw [dim]; norm_num) ?_ (G_measurable i).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,Real.rpow_neg (norm_nonneg _),Real.rpow_two]
  exact G_abs i x

namespace Cut

def χ (R : ℝ) : X → ℝ := η 0 R (2*R)

variable {R : ℝ} (hR : 0 < R) {x : X}

include hR

theorem smooth : ContDiff ℝ ∞ (χ R) :=
  RadialCutoff.smooth _ hR (by linarith)

theorem compact : HasCompactSupport (χ R) :=
  (radial_cutoff (Or.inr rfl) (0:X) hR (show R < 2*R by linarith)).2.1

theorem bounds (x : X) : χ R x ∈ Icc (0:ℝ) 1 :=
  (radial_cutoff (Or.inr rfl) (0:X) hR (show R < 2*R by linarith)).2.2.2.1 x

theorem inner (hx : ‖x‖ ≤ R) : χ R =ᶠ[𝓝 x] fun _ => 1 := by
  apply RadialCutoff.inner_plateau (by linarith : R < 2*R)
  change ‖x - 0‖ < _
  rw [sub_zero]
  linarith

theorem outer (hx : 2*R ≤ ‖x‖) : χ R =ᶠ[𝓝 x] fun _ => 0 := by
  apply RadialCutoff.outer_plateau (by linarith : R < 2*R)
  change _ < ‖x - 0‖
  rw [sub_zero]
  linarith

theorem first (i : Fin 3) (x : X) : ‖D i (χ R) x‖ ≤ c₀ * R⁻¹ := by
  have hh := (RadialCutoff.jet_bounds (by decide : 3 ≤ 3) hR
    (by linarith : R < 2*R) (0:X) x).1
  rw [show 2*R-R = R by ring] at hh
  exact (PiLp.norm_apply_le (D₁ (χ R) x) i).trans hh

theorem first_radial (i : Fin 3) (x : X) : ‖D i (χ R) x‖ ≤ 2*c₀ * ‖x‖⁻¹ := by
  have hc := zero_lt_one.trans_le RadialCutoff.c₀_ge
  rcases le_or_gt (2*R) ‖x‖ with hx | hx
  · rw [D,(outer hR hx).fderiv_eq,fderiv_const_apply,zero_apply,norm_zero]
    positivity
  · by_cases hz : x = 0
    · subst x
      rw [D,(inner hR (by simpa using hR.le : ‖(0:X)‖ ≤ R)).fderiv_eq,
        fderiv_const_apply,zero_apply,norm_zero]
      positivity
    refine (first hR i x).trans ?_
    rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ hR (norm_pos_iff.mpr hz)]
    nlinarith [mul_le_mul_of_nonneg_left hx.le hc.le]

end Cut
end Curvature.Elliptic.CZ
