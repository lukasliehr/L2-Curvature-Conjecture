import Curvature.Registration.Prefix.Parameters.Basic

/-!
# Physical radius and permitted registration times

For `st:fd195-2:parameters` the higher radius uses the registration
function at the selected size. Its second entry remains positive at
zero curvature. Both the time factor and the minimum graph radius
are fixed before choosing a prefix or any family.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Parameters

open Extension.Classical (Choices Setup)
universe u v w z a b
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    {W : Family.Witness.{u,v,w,z,a,b} s cStar Cext M}
    {A : NormalizedInput.{a,b} s cStar Cext M η} {B : Terminal.Bounds.{a,b,z,z,v,w} A}
    (P : Parameters W A B)

def c₁ := min P.witness.c (1/(4*P.F.C))
def rg := (P.F.R₁ + P.F.Rin)/2
def τg := min 1 ((P.F.R₁ - P.F.Rin)/(2*P.F.cb))

theorem c₁_pos : 0 < P.c₁ :=
  lt_min W.positive (div_pos one_pos (mul_pos (by norm_num) W.F.C_pos))

theorem c₁_le : P.c₁ ≤ W.c := min_le_left _ _

theorem strip_length : W.F.C * P.c₁ ≤ 1/4 := by
  have hh := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) W.F.C_pos)).mp
    (show P.c₁ ≤ 1/(4*W.F.C) from min_le_right _ _)
  linarith

theorem rg_pos : 0 < P.rg := half_pos (add_pos W.F.R₁_pos W.F.pos)

theorem rg_bounds : W.F.Rin < P.rg ∧ P.rg < W.F.R₁ := by
  change W.F.Rin < (W.F.R₁ + W.F.Rin)/2 ∧ (W.F.R₁ + W.F.Rin)/2 < W.F.R₁
  constructor <;> linarith [W.F.inner]

theorem τg_range : P.τg ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min zero_lt_one (div_pos (sub_pos.mpr W.F.inner)
    (mul_pos (by norm_num) W.F.cb_pos)),min_le_left _ _⟩

theorem graph_radius : P.rg ≤ W.F.R₁ - W.F.cb * P.τg := by
  have hh := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) W.F.cb_pos)).mp
    (show P.τg ≤ (W.F.R₁ - W.F.Rin)/(2*W.F.cb) from min_le_right _ _)
  change (W.F.R₁ + W.F.Rin)/2 ≤ _
  linarith

variable (hK : 0 ≤ K) (hv : 0 < v₀)

def r := min (W.r₁ hK hv P.registered_size) ((η / (1 + 11*K))^2)

theorem r_pos : 0 < P.r hK hv := by
  have hη := P.size.1
  exact lt_min (W.radius hK hv P.registered_size).1.1 (by positivity)

theorem r_registered : P.r hK hv ≤ W.r₁ hK hv P.registered_size := min_le_left _ _

theorem r_range : P.r hK hv ∈ Ioc (0:ℝ) (min 1 ((η/(1+11*K))^2)) :=
  ⟨P.r_pos hK hv,le_min ((P.r_registered hK hv).trans (W.radius hK hv P.registered_size).1.2)
    (min_le_right _ _)⟩

theorem r_le_one : P.r hK hv ≤ 1 := (P.r_range hK hv).2.trans (min_le_left _ _)

theorem length {d : ℝ} (hd : d ∈ Ioc 0 (P.c₁ * P.r hK hv)) :
    d ≤ W.c * P.r hK hv ∧ W.F.C * (d / P.r hK hv) ∈ Ioc (0:ℝ) (1/4) := by
  have hr := P.r_pos hK hv
  exact ⟨hd.2.trans (mul_le_mul_of_nonneg_right P.c₁_le hr.le),
    mul_pos W.F.C_pos (div_pos hd.1 hr),
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr hd.2) W.F.C_pos.le).trans P.strip_length⟩

theorem subwindow {d τ : ℝ} (hd : d ∈ Ioc 0 (P.c₁ * P.r hK hv * τ))
    (hτ : τ ∈ Ioc 0 P.τg) :
    d ∈ Ioc 0 (P.c₁ * P.r hK hv) ∧ W.F.C * (d / P.r hK hv) ≤ τ := by
  have hr := P.r_pos hK hv
  have h := hd.2.trans (mul_le_of_le_one_right (mul_pos P.c₁_pos hr).le
    (hτ.2.trans P.τg_range.2))
  refine ⟨⟨hd.1,h⟩,?_⟩
  have hd' : d / P.r hK hv ≤ P.c₁ * τ := (div_le_iff₀ hr).mpr
    (hd.2.trans_eq (mul_right_comm _ _ _))
  refine (mul_le_mul_of_nonneg_left hd' W.F.C_pos.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hτ.1.le (P.strip_length.trans (by norm_num))

end Curvature.Registration.Prefix.Parameters
