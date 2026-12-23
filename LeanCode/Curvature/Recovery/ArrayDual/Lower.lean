import Curvature.Recovery.ArrayDual.Basic

/-!
# Lower semicontinuity of the dual norm in a parameter

For `st:fd171-2:array-dual`. A test is fixed in the coordinates of the leaf and used at all
parameters. Its pairing and its gradient energy are integrals of jointly continuous functions over
one compact set, so they are continuous in the parameter, and the energy of a nonzero test is
positive. The dual norm is the supremum of the quotients, hence lower semicontinuous and Borel.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Recovery.ArrayDual

open Chart (Form gram)
open Restart.Completed (Positive density leafVolume length pair)
open Sobolev (Domain axis)
open Sobolev.Homogeneous (Test)

local notation "X" => Domain 3

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The dual norm as a supremum of quotients. The quotient of the zero test is zero. -/
theorem dualNorm_eq_iSup (M : LeafMetric) (Z : X → F) :
    dualNorm M.G Z = ⨆ Ψ : Test F, ENNReal.ofReal (|action M.G Z Ψ| / √(testEnergy M.G Ψ)) := by
  refine le_antisymm (iSup₂_le fun Ψ hΨ => ?_) (iSup_le fun Ψ => ?_)
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup
      (fun Ψ : Test F => ENNReal.ofReal (|action M.G Z Ψ| / √(testEnergy M.G Ψ))) Ψ)
    rcases (Real.sqrt_nonneg (testEnergy M.G Ψ)).eq_or_lt with h₀ | h₀
    · have h : Ψ = 0 := eq_zero_of_testNorm M (by rw [testNorm_eq,← h₀,ENNReal.ofReal_zero])
      rw [h]
      simp [action]
    · rw [testNorm_eq,ENNReal.ofReal_le_one] at hΨ
      exact (le_div_iff₀ h₀).mpr (mul_le_of_le_one_right (abs_nonneg _) hΨ)
  · rcases (Real.sqrt_nonneg (testEnergy M.G Ψ)).eq_or_lt with h₀ | h₀
    · rw [← h₀,div_zero,ENNReal.ofReal_zero]
      exact bot_le
    · rw [ENNReal.ofReal_div_of_pos h₀,ENNReal.div_le_iff (by simpa using h₀) ENNReal.ofReal_ne_top,
        ← testNorm_eq]
      exact action_le M Ψ

/-- Integrals against the volume density over the support of a compact test. -/
theorem integral_support {G : X → Form X} {f : X → ℝ} {s : Set X} (hG : Continuous G)
    (hf : ∀ x ∉ s, f x = 0) :
    ∫ x, f x ∂leafVolume G = ∫ x in s, density (G x) * f x := by
  rw [leafVolume,integral_withDensity_eq_integral_toReal_smul
    (density_continuous hG).measurable.ennreal_ofReal (.of_forall fun x => ENNReal.ofReal_lt_top),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hf x hx,mul_zero]]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (ENNReal.ofReal (density (G x))).toReal * f x = _
  rw [ENNReal.toReal_ofReal (show 0 ≤ density (G x) from Real.sqrt_nonneg _)]

section Parameter

variable {T : Type*} [TopologicalSpace T] {G : T → X → Form X} {Z : T → X → F}

/-- The leaf metric at a parameter. -/
def metricAt (hG : Continuous fun z : T × X => G z.1 z.2) (hp : ∀ t x, Positive (G t x))
    (t : T) : LeafMetric where
  G := G t
  continuous := hG.comp (by fun_prop : Continuous fun x : X => (t,x))
  positive := hp t

variable [FirstCountableTopology T] [LocallyCompactSpace T]
  (hG : Continuous fun z : T × X => G z.1 z.2)
include hG

theorem action_continuous (hZ : Continuous fun z : T × X => Z z.1 z.2) (Ψ : Test F) :
    Continuous fun t => action (G t) (Z t) Ψ := by
  have h (t : T) : action (G t) (Z t) Ψ =
      ∫ x in tsupport Ψ, density (G t x) * ⟪Z t x,Ψ x⟫ :=
    integral_support (hG.comp (by fun_prop : Continuous fun x : X => (t,x))) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_right]
  simp only [h]
  exact continuous_parametric_integral_of_continuous
    (f := fun t x => density (G t x) * ⟪Z t x,Ψ x⟫)
    ((density_continuous hG).mul (hZ.inner (Ψ.continuous.comp continuous_snd)))
    Ψ.hasCompactSupport

variable (hp : ∀ t x, Positive (G t x))
include hp

theorem testEnergy_continuous (Ψ : Test F) : Continuous fun t => testEnergy (G t) Ψ := by
  have h (t : T) : testEnergy (G t) Ψ = ∫ x in tsupport (fderiv ℝ Ψ),
      density (G t x) * pair (G t x) (fderiv ℝ Ψ x) (fderiv ℝ Ψ x) :=
    integral_support (hG.comp (by fun_prop : Continuous fun x : X => (t,x))) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx]
      simp [pair]
  have hd : Continuous fun z : T × X => fderiv ℝ Ψ z.2 :=
    (test_differential Ψ).1.comp continuous_snd
  simp only [h]
  exact continuous_parametric_integral_of_continuous
    (f := fun t x => density (G t x) * pair (G t x) (fderiv ℝ Ψ x) (fderiv ℝ Ψ x))
    ((density_continuous hG).mul (pair_continuous hG (fun z => hp z.1 z.2) hd hd))
    (test_differential Ψ).2

/-- The dual norm of a jointly continuous array is lower semicontinuous in the parameter. -/
theorem dualNorm_lower (hZ : Continuous fun z : T × X => Z z.1 z.2) :
    LowerSemicontinuous fun t => dualNorm (G t) (Z t) := by
  have h (t : T) : dualNorm (G t) (Z t) =
      ⨆ Ψ : Test F, ENNReal.ofReal (|action (G t) (Z t) Ψ| / √(testEnergy (G t) Ψ)) :=
    dualNorm_eq_iSup (metricAt hG hp t) (Z t)
  simp only [h]
  refine lowerSemicontinuous_iSup fun Ψ => Continuous.lowerSemicontinuous ?_
  refine ENNReal.continuous_ofReal.comp ?_
  by_cases h₀ : Ψ = 0
  · subst h₀
    simpa [action] using continuous_const
  refine (action_continuous hG hZ Ψ).abs.div (testEnergy_continuous hG hp Ψ).sqrt fun t hs => h₀ ?_
  refine eq_zero_of_testNorm (metricAt hG hp t) ((testNorm_eq (metricAt hG hp t) Ψ).trans ?_)
  change ENNReal.ofReal √(testEnergy (G t) Ψ) = 0
  rw [hs,ENNReal.ofReal_zero]

theorem dualNorm_measurable [MeasurableSpace T] [OpensMeasurableSpace T]
    (hZ : Continuous fun z : T × X => Z z.1 z.2) : Measurable fun t => dualNorm (G t) (Z t) :=
  (dualNorm_lower hG hp hZ).measurable

end Parameter

end Curvature.Recovery.ArrayDual
