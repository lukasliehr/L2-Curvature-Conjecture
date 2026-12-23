import Curvature.Connection.Temporal.Improvement.Result
import Curvature.Coulomb.Restart.Overlap.Crossing
import Curvature.LowReference.Choices.Scales
import Curvature.LowReference.Prefix.Elliptic
import Curvature.LowReference.SliceData
import Curvature.Strategy.Framed.Estimates.Critical

/-!
# Scales for a provisional unit product

Definition `scale:unit`. The numbers are chosen in the order of the text.

* `UnitBase` contains the low parameters of `st:fd180-2:prefix` with `θ_cap` and `C₀`, the cap
  choices of `st:fm198-2:prepared` on the same preparation, `d_buf`, `C_buf`, M and the distortion
  ceiling `d₀`.
* `BudgetWitnesses` contains one admissible Hessian family, the tolerances `γ_ℓ`, `β_ℓ`, the numbers
  `d₁`, `δ₁`, `K_ℓ` of the elliptic lemma at these parameters and the distortion thresholds of the
  two theorems on the reference lapse and the temporal connection at `(K₀,R_b)`.
* `UnitScale` adds `d_*` and `Δ`. It determines `L = min(m_fr,m_bud)` and `η_loc(E)`.
* `UnitScale.Size` is the condition on the last choices `E > 0` and `0 < η₀ ≤ η_loc(E)`.

All choices precede the datum, the size, the sign and the endpoint. No bound for a signed sum, no
error map and no strict improvement is a hypothesis.
-/

open Set
noncomputable section

namespace Curvature.NormalRecord

open Coulomb.Overlap (crossingTolerance frameMass fermi_crossing)
open Elliptic.Flat (margin)
open Initial.Annulus (Parameters)
open LeafHessian (Tolerances)
open LowReference (SliceTolerances lapse_test)
open LowReference.Selected (BufferNumbers)
open Optical.Lapse (PotentialParameters critical_lapse)
open ReferenceLapse (chartTolerance chartTolerance_pos)
open Terminal (InputChoices ThresholdWitness)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The element a is a witness of the existence statement. -/
def IsWitness {α : Sort*} {q : α → Prop} (_ : ∃ a, q a) (a : α) : Prop := q a

/-! ### The parameters fixed first -/

/-- The first parameters of `scale:unit`. `choices` consists of the low parameters with `R_b`, `K₀`,
`C_L`, `C_prep`, `C_I`, of the wave and frame Hessian bounds, the graph weight and `θ_cap`, and of
`C₀ ≥ max(16,C_prep)`. `thresholds` completes the same preparation to the cap choices of
`st:fm198-2:prepared`, and `buffer` holds `d_buf > 0` and `C_buf ≥ 1`. -/
structure UnitBase (p : Parameters A) where
  choices : PrefixChoices p
  thresholds : ThresholdWitness choices.low.choices.seed
  buffer : BufferNumbers
  M : ℝ
  d₀ : ℝ

namespace UnitBase

variable (B : UnitBase p)

/-- The low choices of the normal record. -/
abbrev low : Low p := B.choices.low

/-- The prepared input on the same preparation. -/
def input : InputChoices p := .ofPreparation B.low.choices.toPreparation B.thresholds

/-- `min(ε_prep,d_buf)`. -/
def capBound : ℝ := min B.input.εprep B.buffer.dbuf

/-- `c_u = 1/(C_prep C₀ M)`. -/
def cu : ℝ := 1 / (B.low.Cprep * B.choices.C₀ * B.M)

/-- The number `m_fr` of `st:x3-180:fermi-crossing` at `C_S = max(1,(4/√3)4^{3/2})` and
`K_fr = 2C_L`, the slice constants for the comparison four and the Ricci bound `2C_L`. -/
def mfr : ℝ := frameMass (max 1 (4 / √3 * 4 ^ (3/2:ℝ))) (2 * B.low.exterior.C)

/-- The conditions on the first parameters. -/
structure Admissible : Prop where
  /-- `C_I = C_buf`. -/
  frame : B.low.CI = B.buffer.Cbuf
  /-- `C_prep ≥ max(2,2C_buf)`. -/
  prep : max 2 (2 * B.buffer.Cbuf) ≤ B.low.Cprep
  /-- `θ_cap ≤ min(ε_prep,d_buf)`. -/
  cap : B.choices.wave.θ ≤ B.capBound
  /-- `M ≥ 4C_buf`. -/
  multiplier : 4 * B.buffer.Cbuf ≤ B.M
  /-- The distortion ceiling is positive. -/
  ceiling : 0 < B.d₀

/-- One has `m_fr > 0`, and `0 ≤ m ≤ m_fr` implies `√2 m ≤ η_ov`. -/
theorem mfr_spec : 0 < B.mfr ∧ ∀ m, 0 ≤ m → m ≤ B.mfr →
    √2 * m ≤ crossingTolerance (max 1 (4 / √3 * 4 ^ (3/2:ℝ))) (2 * B.low.exterior.C) :=
  (fermi_crossing (le_max_left _ _) (by linarith [B.low.exterior.one_le_C])).2

theorem mfr_pos : 0 < B.mfr := B.mfr_spec.1

theorem C₀_pos : 0 < B.choices.C₀ :=
  (by norm_num : (0:ℝ) < 16).trans_le ((le_max_left _ _).trans B.choices.lower)

variable {B}

theorem Admissible.one_le_M (h : B.Admissible) : 1 ≤ B.M := by
  linarith [h.multiplier,B.buffer.one_le]

/-- `0 < c_u` and `2c_u ≤ 1`. -/
theorem Admissible.cu_le (h : B.Admissible) : 0 < B.cu ∧ 2 * B.cu ≤ 1 := by
  have h₂ : 16 ≤ B.choices.C₀ := (le_max_left _ _).trans B.choices.lower
  have h₃ : 2 * 16 ≤ B.low.Cprep * B.choices.C₀ :=
    mul_le_mul B.low.two_le_Cprep h₂ (by norm_num) (by linarith [B.low.two_le_Cprep])
  have h₄ : 2 * 16 * 1 ≤ B.low.Cprep * B.choices.C₀ * B.M :=
    mul_le_mul h₃ h.one_le_M zero_le_one (by linarith)
  have h₅ : 0 < B.low.Cprep * B.choices.C₀ * B.M := by linarith
  refine ⟨one_div_pos.mpr h₅,?_⟩
  rw [cu,mul_one_div,div_le_one h₅]
  linarith

end UnitBase

/-! ### The budget witnesses -/

/-- The property of `d₁`, `δ₁` and of the parameters P with the constant `K_ℓ = P.K` in the clause
of `st:fd180-2:elliptic` for a prescribed family V and prescribed tolerances `γ, β`. Every normal
record over the low choices with `d_* ≤ d₁` and `m ≤ δ₁` has the elliptic data at P, where
`Λ = 2`, `R_* = R_b`, and the family and the tolerances are the given ones. -/
structure EllipticGuarantee (L : Low p) (V : ℝ → ℝ) (γ β d₁ δ₁ : ℝ) (P : PotentialParameters) :
    Prop where
  two : P.Λ = 2
  radius : P.R = L.radius
  family : P.N = V
  first : P.γ = γ
  second : P.β = β
  bounds : ∀ {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε), μ.d ≤ d₁ → N.q.m ≤ δ₁ →
    N.EllipticBounds P

/-- The witnesses exist for all prescribed tolerances, by `st:fd180-2:elliptic`. -/
theorem exists_elliptic (L : Low p) {V : ℝ → ℝ} {γ β : ℝ} (hT : Tolerances V γ β) :
    ∃ (d₁ δ₁ : ℝ) (P : PotentialParameters), 0 < d₁ ∧ 0 < δ₁ ∧
      EllipticGuarantee.{u} L V γ β d₁ δ₁ P := by
  obtain ⟨d₁,δ₁,P,h₁,h₂,-,h₃,h₄,h₅,h₆,h₇,-,H⟩ := elliptic_prescribed.{u} L hT
  exact ⟨d₁,δ₁,P,h₁,h₂,h₃,h₄,h₅,h₆,h₇,H⟩

/-- The budget witnesses of `scale:unit`. They are the family `p ↦ C_p^CZ`, the tolerances `γ_ℓ`,
`β_ℓ`, the thresholds `d₁`, `δ₁` and the parameters with `K_ℓ` of the elliptic lemma, and the
distortion thresholds of `st:a20-reference-lapse:critical` and
`st:a20-temporal-connection:improvement`. -/
structure BudgetWitnesses where
  family : ℝ → ℝ
  γ : ℝ
  β : ℝ
  d₁ : ℝ
  δ₁ : ℝ
  elliptic : PotentialParameters
  dlapse : ℝ
  dtemporal : ℝ

namespace BudgetWitnesses

variable (W : BudgetWitnesses)

/-- `m_bud = min(1,δ₁)`. -/
def mbud : ℝ := min 1 W.δ₁

/-- `d_bud`, the minimum of one, `d₁` and the two distortion thresholds. -/
def dbud : ℝ := min 1 (min W.d₁ (min W.dlapse W.dtemporal))

/-- The conditions on the budget witnesses at the low choices L. The last two fields say that the
numbers are distortion thresholds `d₀` of the two theorems at `(K₀,R_b)` with `R_b = 2^j`. -/
structure Admissible (L : Low p) : Prop where
  /-- The family is admissible, and `γ_ℓ`, `β_ℓ` satisfy the bounds of `st:fm179-2:slice-data`(2),
  see `tolerances_iff`. -/
  tolerances : SliceTolerances W.family W.γ W.β
  d₁_pos : 0 < W.d₁
  δ₁_pos : 0 < W.δ₁
  elliptic : EllipticGuarantee.{u} L W.family W.γ W.β W.d₁ W.δ₁ W.elliptic
  lapse : IsWitness (critical_lapse L.one_le_K₀ L.exterior.jb) W.dlapse
  temporal : IsWitness (Connection.Temporal.Improvement.temporal_improvement L.one_le_K₀
    L.exterior.jb) W.dtemporal

/-- The bounds on the tolerances in the form of the text, with `Q = {3/2,2,3,42/13}`, the bound
`γ₀` of the flat inverse and the tolerance `δ_lap` of the differentiated lapse estimates. -/
theorem tolerances_iff {V : ℝ → ℝ} {γ β : ℝ} : SliceTolerances V γ β ↔
    ReferenceLapse.Admissible V ∧ γ ∈ Ioo (0:ℝ) (1/10) ∧ β ∈ Ioo (0:ℝ) (1/10) ∧
      γ ≤ min margin (min (2 * max (V 2) (V (3/2)))⁻¹ (chartTolerance / (1 + chartTolerance))) ∧
      β ≤ (2 * max (max (V (3/2)) (V 2)) (max (V 3) (V (42/13))))⁻¹ := by
  constructor
  · intro h
    have h₁ := (lapse_test (h.first.2.trans (by norm_num)) chartTolerance_pos.le).mp h.lapse
    obtain ⟨h₂,h₃⟩ := le_min_iff.mp h.first_le
    exact ⟨h.admissible,h.first,h.second,le_min h₂ (le_min h₃ h₁),h.second_le⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    obtain ⟨h₆,h₇⟩ := le_min_iff.mp h₄
    obtain ⟨h₇,h₈⟩ := le_min_iff.mp h₇
    exact ⟨⟨h₁,h₂,h₃,le_min h₆ h₇,h₅⟩,
      (lapse_test (h₂.2.trans (by norm_num)) chartTolerance_pos.le).mpr h₈⟩

variable {W} {L : Low p}

/-- The four numbers `d₁`, `δ₁`, `m_bud`, `d_bud` are positive, and `m_bud, d_bud ≤ 1`. -/
theorem Admissible.positive (h : W.Admissible.{u} L) :
    0 < W.d₁ ∧ 0 < W.δ₁ ∧ W.mbud ∈ Ioc (0:ℝ) 1 ∧ W.dbud ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨_,_,_,_,_,_,h₁,-⟩ := h.lapse
  obtain ⟨_,_,h₂,-⟩ := h.temporal
  exact ⟨h.d₁_pos,h.δ₁_pos,⟨lt_min one_pos h.δ₁_pos,min_le_left _ _⟩,
    ⟨lt_min one_pos (lt_min h.d₁_pos (lt_min h₁ h₂)),min_le_left _ _⟩⟩

theorem dbud_le : W.dbud ≤ 1 ∧ W.dbud ≤ W.d₁ ∧ W.dbud ≤ W.dlapse ∧ W.dbud ≤ W.dtemporal := by
  simpa only [dbud,le_min_iff] using le_refl W.dbud

/-- Every admissible family and every pair of tolerances in the stated range has budget witnesses.
Such tolerances exist by `LowReference.sliceTolerances_exist`. -/
theorem exists_admissible (L : Low p) {V : ℝ → ℝ} {γ β : ℝ} (hT : SliceTolerances V γ β) :
    ∃ W : BudgetWitnesses, W.family = V ∧ W.γ = γ ∧ W.β = β ∧ W.Admissible.{u} L := by
  obtain ⟨d₁,δ₁,P,h₁,h₂,H⟩ := exists_elliptic.{u} L hT.toTolerances
  obtain ⟨a,ha⟩ := critical_lapse L.one_le_K₀ L.exterior.jb
  obtain ⟨b,hb⟩ := Connection.Temporal.Improvement.temporal_improvement L.one_le_K₀ L.exterior.jb
  exact ⟨⟨V,γ,β,d₁,δ₁,P,a,b⟩,rfl,rfl,rfl,⟨hT,h₁,h₂,H,ha,hb⟩⟩

end BudgetWitnesses

/-! ### The scales -/

/-- **Definition** `scale:unit`, the numbers up to `Δ`. -/
structure UnitScale (p : Parameters A) where
  base : UnitBase p
  budget : BudgetWitnesses
  d : ℝ
  Δ : ℝ

namespace UnitScale

variable (U : UnitScale p)

/-- `L = min(m_fr,m_bud)`. -/
def L : ℝ := min U.base.mfr U.budget.mbud

/-- `η_loc(E) = min(1/128,C₀ME,C₀L,Δ/max(1,M/C₀))`. -/
def ηloc (E : ℝ) : ℝ :=
  min (1/128) (min (U.base.choices.C₀ * U.base.M * E) (min (U.base.choices.C₀ * U.L)
    (U.Δ / max 1 (U.base.M / U.base.choices.C₀))))

/-- **Definition** `scale:unit`, the conditions up to `Δ`. -/
structure Admissible : Prop where
  base : U.base.Admissible
  budget : U.budget.Admissible.{u} U.base.low
  /-- `0 < d_* ≤ min(1,d₀,d_bud)`. -/
  distortion : U.d ∈ Ioc 0 (min 1 (min U.base.d₀ U.budget.dbud))
  /-- `e^{2d_*} ≤ 4/3`. -/
  tolerance : Real.exp (2 * U.d) ≤ 4/3
  /-- `0 < Δ ≤ θ_cap`. -/
  gap : U.Δ ∈ Ioc 0 U.base.choices.wave.θ

/-- **Definition** `scale:unit`, the last choices `E > 0` and `0 < η₀ ≤ η_loc(E)`. -/
structure Size (E η₀ : ℝ) : Prop where
  positive : 0 < E
  range : η₀ ∈ Ioc 0 (U.ηloc E)

theorem ηloc_le (E : ℝ) : U.ηloc E ≤ 1/128 ∧ U.ηloc E ≤ U.base.choices.C₀ * U.base.M * E ∧
    U.ηloc E ≤ U.base.choices.C₀ * U.L ∧
      U.ηloc E ≤ U.Δ / max 1 (U.base.M / U.base.choices.C₀) := by
  simpa only [ηloc,le_min_iff] using le_refl (U.ηloc E)

variable {U}

/-- The choices are possible in the order of the text. For all admissible first parameters and
budget witnesses there is `d_*` below any further positive number, and then every
`0 < Δ ≤ θ_cap` is allowed. -/
theorem exists_admissible {B : UnitBase p} (hB : B.Admissible) {W : BudgetWitnesses}
    (hW : W.Admissible.{u} B.low) {a : ℝ} (ha : 0 < a) :
    ∃ d ≤ a, ∀ Δ ∈ Ioc 0 B.choices.wave.θ, (⟨B,W,d,Δ⟩ : UnitScale p).Admissible.{u} := by
  obtain ⟨d,hd,hda,he⟩ := PrefixParameters.exists_distortion
    (lt_min ha (lt_min one_pos (lt_min hB.ceiling hW.positive.2.2.2.1)))
  exact ⟨d,hda.trans (min_le_left _ _),fun Δ hΔ =>
    ⟨hB,hW,⟨hd,hda.trans (min_le_right _ _)⟩,he,hΔ⟩⟩

namespace Admissible

variable (h : U.Admissible.{u})
include h

/-- `0 < L ≤ 1`, `L ≤ m_fr` and `L ≤ m_bud ≤ δ₁`. -/
theorem L_mem : U.L ∈ Ioc (0:ℝ) 1 ∧ U.L ≤ U.base.mfr ∧ U.L ≤ U.budget.mbud ∧
    U.L ≤ U.budget.δ₁ := by
  have hm := h.budget.positive.2.2.1
  exact ⟨⟨lt_min U.base.mfr_pos hm.1,(min_le_right _ _).trans hm.2⟩,min_le_left _ _,
    min_le_right _ _,(min_le_right _ _).trans (min_le_right _ _)⟩

/-- `d_* ≤ d₀`, `d_* ≤ d₁` and `d_*` is at most the two distortion thresholds. -/
theorem d_le : U.d ≤ 1 ∧ U.d ≤ U.base.d₀ ∧ U.d ≤ U.budget.d₁ ∧ U.d ≤ U.budget.dlapse ∧
    U.d ≤ U.budget.dtemporal := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h.distortion.2
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₂
  have hb := BudgetWitnesses.dbud_le (W := U.budget)
  exact ⟨h₁,h₂,h₃.trans hb.2.1,h₃.trans hb.2.2.1,h₃.trans hb.2.2.2⟩

/-- The multipliers `C₀`, M, `d_*` of a normal record. -/
def multipliers : Multipliers U.base.low :=
  U.base.choices.multipliers h.base.one_le_M ⟨h.distortion.1,h.d_le.1⟩

/-- `η_loc(E) > 0` for `E > 0`, so that `η₀` exists. -/
theorem ηloc_pos {E : ℝ} (hE : 0 < E) : 0 < U.ηloc E := by
  have h₀ := U.base.C₀_pos
  have hM : 0 < U.base.M := one_pos.trans_le h.base.one_le_M
  exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (mul_pos h₀ h.L_mem.1.1)
    (div_pos h.gap.1 (lt_max_of_lt_left one_pos))))

/-- The last entry of `η_loc(E)` covers both cap tests, since `2c_u ≤ 1` and
`2c_u η_loc(E) ≤ Δ ≤ θ_cap ≤ min(ε_prep,d_buf)`. -/
theorem cap_tests {E : ℝ} (hE : 0 < E) : 2 * U.base.cu ≤ 1 ∧
    2 * U.base.cu * U.ηloc E ≤ U.Δ ∧ U.Δ ≤ U.base.choices.wave.θ ∧
      U.base.choices.wave.θ ≤ U.base.capBound := by
  refine ⟨h.base.cu_le.2,?_,h.gap.2,h.base.cap⟩
  have h₁ : U.ηloc E ≤ U.Δ := (U.ηloc_le E).2.2.2.trans
    (div_le_self h.gap.1.le (le_max_left _ _))
  exact (mul_le_of_le_one_left (h.ηloc_pos hE).le h.base.cu_le.2).trans h₁

/-- Adding `min(ε_prep,d_buf)/(2c_u)` to the minimum leaves its value unchanged. -/
theorem ηloc_eq {E : ℝ} (hE : 0 < E) :
    min (U.ηloc E) (U.base.capBound / (2 * U.base.cu)) = U.ηloc E := by
  have hc : 0 < 2 * U.base.cu := mul_pos two_pos h.base.cu_le.1
  obtain ⟨-,h₁,h₂,h₃⟩ := h.cap_tests hE
  refine min_eq_left ((le_div_iff₀ hc).mpr ?_)
  rw [mul_comm]
  exact h₁.trans (h₂.trans h₃)

/-- The size tests at `η = C₀Mε ≤ η₀`, `m = Mε`, `β = M²ε`. One has `ε ≤ E`, `m ≤ L`,
`η ≤ 1/128` and `max(η,β) = η max(1,M/C₀) ≤ Δ`, and `d_b ≤ c_u η` implies
`2d_b ≤ min(ε_prep,d_buf)`. -/
theorem tests {E η₀ ε : ℝ} (hE : U.Size E η₀) (hε : 0 < ε)
    (hη : U.base.choices.C₀ * (U.base.M * ε) ≤ η₀) : ε ≤ E ∧ U.base.M * ε ≤ U.L ∧
      U.base.choices.C₀ * (U.base.M * ε) ≤ 1/128 ∧
      max (U.base.choices.C₀ * (U.base.M * ε)) (U.base.M ^ 2 * ε) ≤ U.Δ ∧
      ∀ b, b ≤ U.base.cu * (U.base.choices.C₀ * (U.base.M * ε)) → 2 * b ≤ U.base.capBound := by
  have h₀ := U.base.C₀_pos
  have hM : 0 < U.base.M := one_pos.trans_le h.base.one_le_M
  have hl := hη.trans hE.range.2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := U.ηloc_le E
  have hq : 0 < U.base.choices.C₀ * (U.base.M * ε) := by positivity
  have hm : (0:ℝ) < max 1 (U.base.M / U.base.choices.C₀) := lt_max_of_lt_left one_pos
  have h₅ := (le_div_iff₀ hm).mp (hl.trans h₄)
  have hβ : U.base.M ^ 2 * ε =
      U.base.choices.C₀ * (U.base.M * ε) * (U.base.M / U.base.choices.C₀) := by
    field_simp
  refine ⟨?_,le_of_mul_le_mul_left (hl.trans h₃) h₀,hl.trans h₁,max_le ?_ ?_,fun b hb => ?_⟩
  · have h₆ := hl.trans h₂
    rw [← mul_assoc] at h₆
    exact le_of_mul_le_mul_left h₆ (mul_pos h₀ hM)
  · exact (le_mul_of_one_le_right hq.le (le_max_left _ _)).trans h₅
  · rw [hβ]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hq.le).trans h₅
  · obtain ⟨-,h₆,h₇,h₈⟩ := h.cap_tests hE.positive
    have h₉ : 2 * U.base.cu * (U.base.choices.C₀ * (U.base.M * ε)) ≤
        2 * U.base.cu * U.ηloc E :=
      mul_le_mul_of_nonneg_left hl (mul_pos two_pos h.base.cu_le.1).le
    linarith

end Admissible
end UnitScale

/-! ### The scales over the choices for the normalized prefix -/

namespace PrefixParameters.Admissible

variable {V : PrefixParameters p} (h : V.Admissible.{u})

/-- The first parameters of `scale:unit` from the choices of `st:fd180-5:choices`, with the same low
parameters, cap choices, `θ_cap`, `C₀`, M and `d₀`. -/
def unitBase : UnitBase p :=
  ⟨h.prefixChoices,V.common.cap.thresholds,V.common.cap.buffer,V.multipliers.M,V.common.d₀⟩

/-- The scales with the same `d_*` and with `Δ = δ_pre`. -/
def unitScale (W : BudgetWitnesses) : UnitScale p :=
  ⟨h.unitBase,W,V.multipliers.d,V.δpre⟩

/-- These scales satisfy all conditions when `M ≥ 4C_buf` and `d_* ≤ d_bud`. -/
theorem unitScale_admissible {W : BudgetWitnesses} (hW : W.Admissible.{u} V.low)
    (hM : 4 * V.common.cap.buffer.Cbuf ≤ V.multipliers.M) (hd : V.multipliers.d ≤ W.dbud) :
    (h.unitScale W).Admissible.{u} where
  base := ⟨h.common.cap.frame,h.common.cap.prep,le_min h.ceilings.cap_le.1 h.ceilings.cap_le.2.1,
    hM,h.common.d₀_pos⟩
  budget := hW
  distortion := ⟨V.multipliers.range.1,le_min V.multipliers.range.2 (le_min h.distortion hd)⟩
  tolerance := h.tolerance
  gap := ⟨h.δpre_pos,(V.common.δpre_le _ _).2.2.2.1⟩

end PrefixParameters.Admissible
end Curvature.NormalRecord
