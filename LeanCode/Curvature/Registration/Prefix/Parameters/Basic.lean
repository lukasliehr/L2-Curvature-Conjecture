import Curvature.Registration.Family.Windows
import Curvature.Registration.Family.Energy.Witness
import Curvature.Registration.Prefix.Physical
import Curvature.Terminal.Bounds
import Curvature.Regional.Balance.Constants

/-!
# Choices before fixing a physical prefix

Definition `st:fd195-2:parameters`. The entire registration witness,
the signed input and its terminal bounds are fixed parameters. Thus
all orders refer to the same functions, constants and witnesses.
The energy witness can be any valid choice at the prescribed three
constants.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix

open Extension.Classical (Choices Setup)
universe u v w z a b
variable {c : Choices} {s : Setup c} {cStar Cext M η : ℝ}

structure Parameters (W : Family.Witness.{u,v,w,z,a,b} s cStar Cext M)
    (A : NormalizedInput.{a,b} s cStar Cext M η)
    (_B : Terminal.Bounds.{a,b,z,z,v,w} A) where
  ηf : ℝ
  flux : ηf ∈ Ioc (0:ℝ) W.η₀
  small_f : 2*M*ηf ≤ 1/2
  bulk_f : 36 * Regional.bulkConstant (2*M) * ηf ≤ 1
  ηE : ℝ
  ME : ℝ
  energy : Family.EnergyWitness.{u,v,w,z,a,b,0} W.F.Λ W.F.C' M ηE ME
  size : η ∈ Ioc (0:ℝ) (min ηf (min ηE (1/W.F.C')))

namespace Parameters

variable (W : Family.Witness.{u,v,w,z,a,b} s cStar Cext M)
    (A : NormalizedInput.{a,b} s cStar Cext M η)
    (B : Terminal.Bounds.{a,b,z,z,v,w} A)

def ofEnergy (ηf : ℝ) (hflux : ηf ∈ Ioc (0:ℝ) W.η₀)
    (hs : 2*M*ηf ≤ 1/2) (hb : 36 * Regional.bulkConstant (2*M) * ηf ≤ 1)
    {ηE ME : ℝ} (E : Family.EnergyWitness.{u,v,w,z,a,b,0} W.F.Λ W.F.C' M ηE ME)
    (hηf : η ≤ ηf) (hηE : η ≤ ηE) (hc : η ≤ 1/W.F.C') : Parameters W A B :=
  ⟨ηf,hflux,hs,hb,ηE,ME,E,A.size.1,le_min hηf (le_min hηE hc)⟩

variable {W A B} (P : Parameters W A B)

abbrev witness (_P : Parameters W A B) := W
abbrev input (_P : Parameters W A B) := A
abbrev bounds (_P : Parameters W A B) := B
abbrev F (_P : Parameters W A B) := W.F

theorem le_flux : η ≤ P.ηf := P.size.2.trans (min_le_left _ _)
theorem le_energy : η ≤ P.ηE := (P.size.2.trans (min_le_right _ _)).trans (min_le_left _ _)

include P in
theorem registered_size : η ∈ Ioc (0:ℝ) W.η₀ :=
  ⟨P.size.1,P.le_flux.trans P.flux.2⟩

include P in
theorem small : 2*M*η ≤ 1/2 :=
  (mul_le_mul_of_nonneg_left P.le_flux
    (mul_nonneg (by norm_num) (zero_le_one.trans A.comparison))).trans P.small_f

include P in
theorem bulk : 36 * Regional.bulkConstant (2*M) * η ≤ 1 := by
  have hh : 1 ≤ 2*M := by linarith [A.comparison]
  exact (mul_le_mul_of_nonneg_left P.le_flux
    (mul_nonneg (by norm_num) (Regional.bulkConstant_nonneg hh))).trans P.bulk_f

def η' := P.F.C' * η

theorem eta_le : η ≤ P.η' :=
  le_mul_of_one_le_left P.size.1.le W.F.C'_ge

theorem eta_range : P.η' ∈ Ioc (0:ℝ) 1 := by
  have hc := (P.size.2.trans (min_le_right _ _)).trans (min_le_right _ _)
  exact ⟨P.size.1.trans_le P.eta_le,
    (mul_comm W.F.C' η).trans_le ((le_div_iff₀ (zero_lt_one.trans_le W.F.C'_ge)).mp hc)⟩

end Parameters
end Curvature.Registration.Prefix
