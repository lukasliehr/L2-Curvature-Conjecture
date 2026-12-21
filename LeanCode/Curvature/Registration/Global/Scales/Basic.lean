import Curvature.Registration.Family.Windows
import Curvature.Regional.Balance.Constants
import Curvature.Harmonic.PhysicalRadius

/-!
# Comparison scales before the physical development

Definition 120.20 (`st:fm181-3:scales`). A single registration
witness keeps its entire radius function. The signed input is fixed
at the same parameters and size for all uses on physical windows.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Global
open Harmonic (X)
open Temporal (Leaf)
open Extension.Classical (Choices Setup)
local notation "S₃" => 𝓘(ℝ,X)
universe u v w z a b

set_option linter.checkUnivs false in
structure Scales {c : Choices} (s : Setup c) (cStar Cext M η : ℝ) where
  hc : 0 < cStar
  hC : 1 ≤ Cext
  hM : 1 ≤ M
  W : Family.Witness.{u,v,w,z,a,b} s cStar Cext M
  size : η ∈ Ioc (0:ℝ) W.η₀
  small : 2*M*η ≤ 1/2
  bulk : 36 * Regional.bulkConstant (2*M) * η ≤ 1
  signed : SignedReference.{a,b} s cStar Cext M η

namespace Scales

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    (S : Scales.{u,v,w,z,a,b} s cStar Cext M η)

def ofWitness (W : Family.Witness.{u,v,w,z,a,b} s cStar Cext M)
    (A : SignedReference.{a,b} s cStar Cext M η)
    (hη : η ≤ W.η₀) (hsmall : 2*M*η ≤ 1/2)
    (hbulk : 36 * Regional.bulkConstant (2*M) * η ≤ 1) :
    Scales.{u,v,w,z,a,b} s cStar Cext M η :=
  ⟨A.factor,A.extensionConstant,A.comparison,W,⟨A.size.1,hη⟩,hsmall,hbulk,A⟩

abbrev F := S.W.F

def cΩ := min S.W.c (1/(4*S.F.C))

theorem cΩ_pos : 0 < S.cΩ :=
  lt_min S.W.positive (div_pos one_pos (mul_pos (by norm_num) S.F.C_pos))

theorem cΩ_le : S.cΩ ≤ S.W.c := min_le_left _ _

theorem strip_length : S.F.C * S.cΩ ≤ 1/4 := by
  have hh := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) S.F.C_pos)).mp
    (show S.cΩ ≤ 1/(4*S.F.C) from min_le_right _ _)
  linarith

open Harmonic.LimitNotation (ε₁ ε₁_pos)

theorem tolerance : ε₁ ∈ Ioc (0:ℝ) ε₁ := ⟨ε₁_pos,le_rfl⟩

def harmonic (K : ℝ) (hv : 0 < v₀) := Harmonic.physicalRadius (11*K) hv tolerance

theorem harmonic_pos (K : ℝ) (hv : 0 < v₀) : 0 < harmonic K hv :=
  Harmonic.physicalRadius_pos _ _ _

variable (hK : 0 ≤ K) (hv : 0 < v₀)

def r := min 1 (min (harmonic K hv / 4) (S.W.r₁ hK hv S.size))

theorem r_pos : 0 < S.r hK hv :=
  lt_min zero_lt_one (lt_min (div_pos (harmonic_pos K hv) (by norm_num))
    (S.W.radius hK hv S.size).1.1)

theorem r_le_one : S.r hK hv ≤ 1 := min_le_left _ _

theorem r_le_harmonic : S.r hK hv ≤ harmonic K hv / 4 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem r_le_registered : S.r hK hv ≤ S.W.r₁ hK hv S.size :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem r_le_physical : S.r hK hv ≤ Family.physicalRadius K hv η :=
  (S.r_le_registered hK hv).trans (S.W.radius hK hv S.size).2

theorem short {t : ℝ} (ht : t ≤ S.cΩ * S.r hK hv) :
    t ≤ S.W.c * S.r hK hv ∧ S.F.C * (t/S.r hK hv) ≤ 1/4 := by
  have hr := S.r_pos hK hv
  exact ⟨ht.trans (mul_le_mul_of_nonneg_right S.cΩ_le hr.le),
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr ht) S.F.C_pos.le).trans S.strip_length⟩

end Scales
end Curvature.Registration.Global
