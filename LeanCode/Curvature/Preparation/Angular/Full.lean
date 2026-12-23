import Curvature.Aggregation.PrefixData.Parameters
import Curvature.Preparation.Angular.Caps

/-!
# The full prefix parameters with the caps of the family

Step 2 of `st:ff208-1:angular`. Let the parameters of `D₁` have `r_* = 1` and `d_in = 1/4`, and let
the comparison numbers `1 ≤ K ≤ A` be fixed. The diameter is `d₀ = 1/(4K) ≤ d_in` and the aperture
is `c_* = ½min{c_a,1/(1200AK³)}`, where `c_a` is the minimum of `c_{*,0}`, `c_F`, the shear bound
and `1/512`. All tests of `st:fd147-3:parameters` hold for these numbers. The cap systems are those
of the fixed family of partitions.
-/

open Set
noncomputable section

universe u

namespace Curvature.Preparation

open Aggregation.PrefixData (Comparisons FullChoices IndividualCaps IndividualChoices)
open Initial.Annulus (Parameters)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : IndividualChoices p} (F : Comparisons.{u} C)

/-- The aperture `c_* = ½min{c_a,1/(1200AK³)}`. -/
def familyAperture : ℝ := min C.ceiling (1 / (1200 * F.A * F.K^3)) / 2

/-- The bound `c_a` of the aperture is the minimum of `c_{*,0}`, `c_F` and the shear bound. -/
theorem ceiling_eq (C : IndividualChoices p) :
    C.ceiling = min (min C.tests.c C.cF) C.cShear := by
  have h : min (min C.tests.c C.cF) C.cShear ≤ 1/512 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans C.witness.margins.1)
  rw [IndividualChoices.ceiling,← min_assoc,min_eq_left h]

/-- The aperture is positive and at most `c_a` and `1/8`, and the three tests of the full prefix
hold at `r_* = 1` and `d₀ = 1/(4K)`. The last one has the bound `1/4+1/(32K)`. -/
theorem familyAperture_spec : (0 < familyAperture F ∧ familyAperture F ≤ C.ceiling ∧
      familyAperture F ≤ 1/8) ∧ familyAperture F ≤ (128 * F.K^2)⁻¹ ∧
    12 * max 1 (max F.A F.K) * familyAperture F ≤ (100 * F.K^3)⁻¹ ∧
    F.K * (1 / (4*F.K) + 4 * familyAperture F) ≤ 1/4 + 1 / (32*F.K) ∧
      1/4 + 1 / (32*F.K) ≤ 1 := by
  have hK : 1 ≤ F.K := F.spec.1.2.2.2.2.1
  have hA : F.K ≤ F.A := F.K_le_A₀.trans F.A₀_le_A
  have hK₀ : 0 < F.K := one_pos.trans_le hK
  have hA₀ : 0 < F.A := hK₀.trans_le hA
  have h₁ : 0 < familyAperture F := half_pos (lt_min C.ceiling_pos (by positivity))
  have h₂ : familyAperture F ≤ C.ceiling :=
    (half_le_self (le_min C.ceiling_pos.le (by positivity))).trans (min_le_left _ _)
  have h₃ : familyAperture F ≤ 1 / (1200 * F.A * F.K^3) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have h₄ : F.A * familyAperture F ≤ 1 / (2400 * F.K^3) := by
    calc F.A * familyAperture F ≤ F.A * (1 / (1200 * F.A * F.K^3) / 2) := by gcongr
      _ = 1 / (2400 * F.K^3) := by field_simp; norm_num
  have h₅ : familyAperture F ≤ 1 / (2400 * F.K^3) :=
    (le_mul_of_one_le_left h₁.le (hK.trans hA)).trans h₄
  have h₆ : familyAperture F ≤ (128 * F.K^2)⁻¹ := by
    rw [← one_div]
    refine h₅.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have : F.K^2 ≤ F.K^3 := pow_le_pow_right₀ hK (by norm_num)
    nlinarith [sq_nonneg F.K]
  refine ⟨⟨h₁,h₂,h₂.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)))⟩,h₆,
    ?_,?_,?_⟩
  · rw [max_eq_left hA,max_eq_right (hK.trans hA),mul_assoc,← one_div]
    calc 12 * (F.A * familyAperture F) ≤ 12 * (1 / (2400 * F.K^3)) := by gcongr
      _ = 1 / (200 * F.K^3) := by field_simp; norm_num
      _ ≤ 1 / (100 * F.K^3) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · calc F.K * (1 / (4*F.K) + 4 * familyAperture F)
        ≤ F.K * (1 / (4*F.K) + 4 * (128 * F.K^2)⁻¹) := by gcongr
      _ = 1/4 + 1 / (32*F.K) := by field_simp; ring
  · have : 1 / (32*F.K) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

/-- The diameter `d₀ = 1/(4K)` is at most `1/4`. -/
theorem familyDiameter : 1 / (4*F.K) ∈ Ioc (0:ℝ) (1/4) := by
  have hK : 1 ≤ F.K := F.spec.1.2.2.2.2.1
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

/-- The caps of the family for the parameters of `D₁` with `r_* = 1` and `d_in = 1/4`. -/
def familyCaps (hr : C.r = 1) (hd : C.tests.dIn = 1/4) : IndividualCaps C where
  caps := familyConstants ⟨(familyAperture_spec F).1.1,(familyAperture_spec F).1.2.2⟩
    (familyDiameter F)
  r_eq := hr.symm
  diameter := (familyDiameter F).2.trans_eq hd.symm
  radius := (familyAperture_spec F).1.2.1
  ray := by
    have h₁ : familyAperture F ≤ C.tests.c :=
      (familyAperture_spec F).1.2.1.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h₂ := C.tests.one_le_C₁
    have h₃ := C.witness.margins.2
    rw [hr] at h₃
    refine le_trans ?_ h₃
    change 192 * C.tests.C₁ * Real.exp C.tests.Kr * familyAperture F ≤ _
    gcongr
  system := familySystem _ _

/-- The full parameters with the comparisons F and the caps of the family. -/
def familyChoices (hr : C.r = 1) (hd : C.tests.dIn = 1/4) : FullChoices.{u} p :=
  { C with
    comparisons := F
    cap := familyCaps F hr hd
    aperture := (familyAperture_spec F).2.1
    margin := by
      change 6 * (2 * max 1 (max F.A F.K)) * familyAperture F / 1 ≤ _
      rw [div_one]
      exact (by ring : 6 * (2 * max 1 (max F.A F.K)) * familyAperture F =
        12 * max 1 (max F.A F.K) * familyAperture F).trans_le (familyAperture_spec F).2.2.1
    diameter := (familyAperture_spec F).2.2.2.1.trans (familyAperture_spec F).2.2.2.2 }

/-- The full parameters have the given parameters of `D₁`, the comparisons F and the numbers
`c_* = ½min{c_a,1/(1200AK³)}`, `c₀ = r_* = 1`, `d₀ = 1/(4K)`. Their systems are formed from the
family of `st:ff208-1:caps`. -/
theorem familyChoices_spec (hr : C.r = 1) (hd : C.tests.dIn = 1/4) :
    (familyChoices F hr hd).toIndividualChoices = C ∧ (familyChoices F hr hd).comparisons = F ∧
      ((familyChoices F hr hd).cap.caps.c = familyAperture F ∧
        (familyChoices F hr hd).cap.caps.c₀ = 1 ∧ (familyChoices F hr hd).cap.caps.r = 1 ∧
          (familyChoices F hr hd).cap.caps.d₀ = 1 / (4*F.K)) ∧
        IsFamily (familyChoices F hr hd).cap.system :=
  ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,familySystem_isFamily _ _⟩

end Curvature.Preparation
