import Curvature.NormalRecord.Profile
import Curvature.Strategy.Selected.Exterior

/-!
# The choices of the normal record

For `st:fd180-1:normal-record`. The low choices are fixed first: the common preparation with one
pair of inverse witnesses, the homogeneous profile ψ, the exterior constants with their conclusion,
and the constants `K₀`, `C_data`, `C_I` and `C_prep`. The multipliers `C₀`, M and `d_*` may depend
on them. The datum, its sign, the interval and the size ε are chosen after all of these.
-/

open Filter Set
open scoped ENNReal
noncomputable section

namespace Curvature.NormalRecord

open Initial.Annulus (Parameters)
open Optical.Lapse (NormalData ReferenceBounds ReferenceConstants)
open ProductSlab.FixedPhase (Partition)
open Strategy.Provisional (Choices)
open Strategy.Selected (Numbers)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}

/-- The low choices of a normal record. The field `guarantee` is the conclusion of
`st:a20-reference-unit:exterior` for the fixed exterior constants. -/
structure Low (p : Parameters A) where
  choices : Choices p
  profile : Partition
  exterior : ReferenceConstants A
  guarantee : ∀ {Z : Extension.Classical.ReferenceData A} {τ ε s m : ℝ} {D : NormalData s m},
    Optical.Lapse.ReferenceSlab Z τ ε D → ∀ d ∈ Icc 0 exterior.d₀,
      D.distortion ≤ ENNReal.ofReal d → m ≤ exterior.m₀ → ReferenceBounds exterior D
  K₀ : ℝ
  Cdata : ℝ
  CI : ℝ
  Cprep : ℝ
  one_le_K₀ : 1 ≤ K₀
  one_le_Cdata : 1 ≤ Cdata
  one_le_CI : 1 ≤ CI
  two_le_Cprep : 2 ≤ Cprep

variable {p : Parameters A}

/-- The coefficient radius `R_* = R_b` of the exterior constants. -/
def Low.radius (L : Low p) : ℝ := Exterior.radius L.exterior.jb

/-- The radii satisfy `8 ≤ R_*` and `2R_* ≤ R_p`, and the thresholds `0 < m₀ ≤ η_p ≤ η_b ≤ 1`. -/
theorem Low.radius_le (L : Low p) : 8 ≤ L.radius ∧ 2 * L.radius ≤ Exterior.radius L.exterior.jp ∧
    0 < L.exterior.m₀ ∧ L.exterior.m₀ ≤ L.exterior.ηp ∧ L.exterior.ηp ≤ L.exterior.ηb ∧
    L.exterior.ηb ≤ 1 := by
  have h := L.exterior.inner
  exact ⟨by unfold Low.radius; linarith,L.exterior.outer,L.exterior.thresholds⟩

/-- Low choices exist with a given preparation, a given profile and given constants. -/
theorem exists_low (P : Choices p) (ψ : Partition) {K₀ Cdata CI Cprep : ℝ} (h₀ : 1 ≤ K₀)
    (h₁ : 1 ≤ Cdata) (h₂ : 1 ≤ CI) (h₃ : 2 ≤ Cprep) : ∃ L : Low p, L.choices = P ∧
      L.profile = ψ ∧ L.K₀ = K₀ ∧ L.Cdata = Cdata ∧ L.CI = CI ∧ L.Cprep = Cprep := by
  obtain ⟨k,hk⟩ := Optical.Lapse.reference_exterior A
  exact ⟨⟨P,ψ,k,hk,K₀,Cdata,CI,Cprep,h₀,h₁,h₂,h₃⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The multipliers `C₀ ≥ max{16,C_prep}`, `M ≥ 1` and `0 < d_* ≤ 1`. -/
structure Multipliers (L : Low p) where
  C₀ : ℝ
  M : ℝ
  d : ℝ
  lower : max 16 L.Cprep ≤ C₀
  one_le_M : 1 ≤ M
  range : d ∈ Ioc (0:ℝ) 1

namespace Multipliers

variable {L : Low p} (μ : Multipliers L) {ε : ℝ}

theorem sixteen_le : 16 ≤ μ.C₀ := (le_max_left _ _).trans μ.lower

theorem Cprep_le : L.Cprep ≤ μ.C₀ := (le_max_right _ _).trans μ.lower

/-- The numbers of the selected datum at the size ε. -/
def numbers (h : ε ∈ Ioc (0:ℝ) 1) : Numbers where
  CI := L.CI
  Cprep := L.Cprep
  C₀ := μ.C₀
  M := μ.M
  ε := ε
  d := μ.d
  one_le_CI := L.one_le_CI
  two_le_Cprep := L.two_le_Cprep
  one_le_C₀ := le_trans (by norm_num) μ.sixteen_le
  one_le_M := μ.one_le_M
  scale := h
  nonneg := μ.range.1.le

/-- The sizes `m = Mε`, `η = C₀m` and `β = Mm = M²ε`. -/
theorem numbers_eq (h : ε ∈ Ioc (0:ℝ) 1) : (μ.numbers h).m = μ.M * ε ∧
    (μ.numbers h).η = μ.C₀ * (μ.M * ε) ∧ (μ.numbers h).β = μ.M * (μ.M * ε) ∧
    (μ.numbers h).β = μ.M ^ 2 * ε := ⟨rfl,rfl,(μ.numbers h).β_eq,rfl⟩

/-- The sizes satisfy `0 < ε ≤ m ≤ η` and `16m ≤ η`. -/
theorem numbers_le (h : ε ∈ Ioc (0:ℝ) 1) : 0 < ε ∧ ε ≤ (μ.numbers h).m ∧
    (μ.numbers h).m ≤ (μ.numbers h).η ∧ 16 * (μ.numbers h).m ≤ (μ.numbers h).η :=
  ⟨h.1,(μ.numbers h).ε_le_m,(μ.numbers h).m_le_η,
    mul_le_mul_of_nonneg_right μ.sixteen_le (μ.numbers h).m_pos.le⟩

end Multipliers

end Curvature.NormalRecord
