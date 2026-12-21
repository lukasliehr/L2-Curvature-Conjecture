import Curvature.Registration.Prefix.Induction.Local
import Curvature.Registration.Prefix.Induction.Width

/-!
# Choosing successive constants before the physical input

Lemma 130.18 (`st:fd195-2:induction`). At one order, take a common
majorant for the bounds already obtained at lower orders and keep
the smallest width. The next width accounts for the two absorptions.
The next bound includes the propagation cost on the entire prescribed
time interval and the square sum on every permitted window.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Registration.Prefix.Induction

/-- All the local estimates use extended norms. These coefficients
are finite numerical choices made before the family. -/
structure Factors where
  energy : ℝ≥0∞
  source : ℝ≥0∞
  flux : ℝ≥0∞
  energy_finite : energy < ⊤
  source_finite : source < ⊤
  flux_finite : flux < ⊤
  terminal : ℝ
  budget : ℝ
  product : ℝ
  trace : ℝ
  first : ℝ
  initial : ℝ

structure Stage where
  C : ℝ
  τ : ℝ
  one_le : 1 ≤ C
  positive : 0 < τ

namespace Factors
variable (f : Factors) (j : ℕ) (s : Stage)

abbrev B := ENNReal.ofReal f.budget
abbrev K := ENNReal.ofReal f.product
abbrev T := ENNReal.ofReal f.trace
abbrev P := ENNReal.ofReal f.first

def A := max 1 (f.energy * (1 + f.source)).toReal
def remainder := restCost j f.K (ENNReal.ofReal s.C) f.flux (f.B * ENNReal.ofReal s.C)

def family := familyCost (ENNReal.ofReal s.C) (ENNReal.ofReal f.A)
  f.T f.B f.P (f.remainder j s)

def L := max 1 (max f.terminal (f.family j s).toReal)
def U := 4 * (f.L j s)^2

theorem A_ge : 1 ≤ f.A := le_max_left _ _
theorem L_ge : 1 ≤ f.L j s := le_max_left _ _
theorem U_ge : 1 ≤ f.U j s :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (f.L_ge j s))

theorem A_bound : f.energy * (1 + f.source) ≤ ENNReal.ofReal f.A :=
  (ENNReal.ofReal_toReal (ENNReal.mul_ne_top f.energy_finite.ne
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,f.source_finite.ne⟩))).symm.trans_le
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))

theorem terminal_bound : ENNReal.ofReal f.terminal ≤ ENNReal.ofReal (f.L j s) :=
  ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))

theorem family_finite : f.family j s ≠ ⊤ := by
  unfold family familyCost remainder restCost fluxCost
  have hh := f.flux_finite.ne
  simp [B,K,T,P,ENNReal.add_eq_top,ENNReal.mul_eq_top,hh]

theorem family_bound : f.family j s ≤ ENNReal.ofReal (f.L j s) :=
  (ENNReal.ofReal_toReal (f.family_finite j s)).symm.trans_le
    (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))

variable (η δ Tlow : ℝ)

def τ := width s.τ f.A (f.L j s) η

theorem τ_le : f.τ j s η ≤ s.τ := width_mono _ _ _ _
theorem τ_pos (hη : 0 < η) : 0 < f.τ j s η :=
  width_pos s.positive f.A_ge (f.L_ge j s) hη

def globalFactor :=
  propagated Tlow (δ * f.τ j s η) (f.U j s) (max 1 f.initial)

theorem global_ge : 1 ≤ f.globalFactor j s η δ Tlow :=
  iterate_ge (f.U_ge j s) (le_max_left _ _) _

def advance (hη : 0 < η) : Stage where
  C := max s.C (max (f.globalFactor j s η δ Tlow)
    (f.L j s * (1 + 3 * f.globalFactor j s η δ Tlow)))
  τ := f.τ j s η
  one_le := s.one_le.trans (le_max_left _ _)
  positive := f.τ_pos j s η hη

variable (hη : 0 < η)

theorem C_le : s.C ≤ (f.advance j s η δ Tlow hη).C := le_max_left _ _

theorem global_le :
    f.globalFactor j s η δ Tlow ≤ (f.advance j s η δ Tlow hη).C :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem family_le :
    f.L j s * (1 + 3 * f.globalFactor j s η δ Tlow) ≤ (f.advance j s η δ Tlow hη).C :=
  (le_max_right _ _).trans (le_max_right _ _)

end Factors
end Curvature.Registration.Prefix.Induction
