import Curvature.Analysis.Elementary.Norms
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Intermediate Lebesgue spaces for a linear family

For Lemma `st:fd007-1:H2-inclusions`. Two bounded linear maps into `L²` and `L^∞` with the same
values almost everywhere give a bounded linear map into every `L^p`, `2 ≤ p`.
-/

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Coulomb.Window.Inclusions

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : F →L[ℝ] Lp W 2 μ) (B : F →L[ℝ] Lp W ⊤ μ) (hAB : ∀ u, ⇑(A u) =ᵐ[μ] ⇑(B u))

include hAB in
theorem power_mem {p : ℝ≥0∞} (hp : 2 ≤ p) (u : F) : MemLp (⇑(A u)) p μ ∧
    (eLpNorm (⇑(A u)) p μ).toReal ≤ (‖A‖ + ‖B‖) * ‖u‖ := by
  have h₂ := Lp.memLp (A u)
  have hi : MemLp (⇑(A u)) ⊤ μ := (memLp_congr_ae (hAB u)).mpr (Lp.memLp (B u))
  have ha : (eLpNorm (⇑(A u)) 2 μ).toReal ≤ ‖A‖ * ‖u‖ := by
    rw [← Lp.norm_def]
    exact A.le_opNorm u
  have hb : (eLpNorm (⇑(A u)) ⊤ μ).toReal ≤ ‖B‖ * ‖u‖ := by
    rw [eLpNorm_congr_ae (hAB u), ← Lp.norm_def]
    exact B.le_opNorm u
  have h₀ := norm_nonneg u
  have hA := A.opNorm_nonneg
  have hB := B.opNorm_nonneg
  have hA' : ‖A‖ * ‖u‖ ≤ (‖A‖ + ‖B‖) * ‖u‖ := by nlinarith
  have hB' : ‖B‖ * ‖u‖ ≤ (‖A‖ + ‖B‖) * ‖u‖ := by nlinarith
  rcases eq_or_ne p ⊤ with rfl | hp'
  · exact ⟨hi, hb.trans hB'⟩
  have hq : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  obtain ⟨hm, hn⟩ := FiniteBochner.bounded_interpolation hq h₂ hi
  rw [ENNReal.ofReal_toReal hp'] at hm hn
  refine ⟨hm, hn.trans ?_⟩
  have hc : 0 ≤ (‖A‖ + ‖B‖) * ‖u‖ := by positivity
  have hq₀ : 0 < p.toReal := zero_lt_two.trans_le hq
  have he : 2 / p.toReal ≤ 1 := (div_le_one hq₀).mpr hq
  have he' : 0 ≤ 1 - 2 / p.toReal := by linarith
  refine (mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg (ha.trans hA') (by positivity))
    (Real.rpow_le_rpow ENNReal.toReal_nonneg (hb.trans hB') he')
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg hc _)).trans_eq ?_
  rw [← Real.rpow_add_of_nonneg hc (by positivity) he', add_sub_cancel, Real.rpow_one]

/-- The bounded map into the intermediate space. -/
def powerMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) : F →L[ℝ] Lp W p μ :=
  LinearMap.mkContinuous
    { toFun := fun u => (power_mem A B hAB hp u).1.toLp (⇑(A u))
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        rw [map_add]
        exact Lp.coeFn_add (A u) (A v)
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        rw [map_smul]
        exact Lp.coeFn_smul c (A u) }
    (‖A‖ + ‖B‖) fun u => by
      refine (Lp.norm_toLp (⇑(A u)) (power_mem A B hAB hp u).1).trans_le ?_
      exact (power_mem A B hAB hp u).2

theorem powerMap_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) (u : F) :
    ⇑(powerMap A B hAB p hp u) =ᵐ[μ] ⇑(A u) := (power_mem A B hAB hp u).1.coeFn_toLp

end Curvature.Coulomb.Window.Inclusions
