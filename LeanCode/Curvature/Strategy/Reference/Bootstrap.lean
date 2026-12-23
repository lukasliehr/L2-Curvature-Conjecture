import Curvature.Strategy.Reference.Setting

/-!
# The scalar premise and the reference bootstrap assumptions

Definition `st:low-reference:bootstrap`. The quantity `Φ_8^ref(s)` is the least constant in the
estimate of `A ∂φ` by `𝔉_s(φ) + 𝔈_s(φ)`. It is the label (B8') of the fixed-phase convention of the
slab. The source quantity `Φ_F(s)` is the norm of `∂(□B)` for the smooth normalized potential `B` of
the prefix, and `+∞` if there is none. The other quantities and thresholds are those of the
fixed-phase convention. The reference bootstrap bounds the seven tried quantities on every prefix.
The other seven are outputs.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open Extension.Classical (Choices Setup)
open Harmonic (X)
open Label

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

namespace Slab

variable (S : Slab.{u})

/-- `B` is the slice-normalized potential of all leaves and is smooth up to both caps. -/
structure SmoothPotential (B : Fin 3 × Pair → S.M → ℝ) : Prop where
  potential : S.IsPotential S.J.carrier B
  smooth : ∀ a, SmoothScalar A₄ (B a)

/-- The norm `‖∂(□B)‖₂` over the slab, in the square sum over the three spatial derivatives and the
independent lowered entries. It is `+∞` if the smooth potential is not available. -/
def sourceNorm : ℝ≥0∞ :=
  ⨅ (B : Fin 3 × Pair → S.M → ℝ) (_ : S.SmoothPotential B),
    eLpNorm (S.len (S.grad fun a => S.setting.box (B a))) 2 S.dM

theorem card_potential : Fintype.card (Fin 3 × Pair) = 18 := by decide

variable {S}

/-- The smooth potential is unique. -/
theorem SmoothPotential.unique {B B' : Fin 3 × Pair → S.M → ℝ} (h : S.SmoothPotential B)
    (h' : S.SmoothPotential B') : B = B' := by
  funext a p
  let s : S.J := ⟨S.t p,S.maximal.values p⟩
  haveI : (S.μ s).IsOpenPosMeasure := ⟨fun _ ho hn => (Coarea.volume_open_pos
    (EuclideanSpace.basisFun (Fin 3) ℝ) (S.riemannian s) ho hn).ne'⟩
  have hc {F : S.M → ℝ} (hF : SmoothScalar A₄ F) : Continuous fun z : S.Leaf s => F z.val :=
    hF.mdifferentiable.continuous.comp continuous_subtype_val
  have he := (Continuous.ae_eq_iff_eq (S.μ s) (hc (h.smooth a)) (hc (h'.smooth a))).mp
    ((h'.potential s s.property a).ae_eq (h.potential s s.property a))
  exact congrFun he ⟨p,rfl⟩

theorem sourceNorm_eq {B : Fin 3 × Pair → S.M → ℝ} (h : S.SmoothPotential B) :
    S.sourceNorm = eLpNorm (S.len (S.grad fun a => S.setting.box (B a))) 2 S.dM :=
  le_antisymm (iInf₂_le B h) (le_iInf₂ fun B' h' => by rw [h.unique h'])

theorem sourceNorm_top (h : ∀ B, ¬S.SmoothPotential B) : S.sourceNorm = ⊤ :=
  iInf₂_eq_top.mpr fun B hB => (h B hB).elim

/-- A finite value gives the smooth potential. -/
theorem sourceNorm_available (h : S.sourceNorm < ⊤) : ∃ B, S.SmoothPotential B := by
  by_contra hn
  push Not at hn
  exact h.ne (sourceNorm_top hn)

end Slab

/-- The labels of the reference bootstrap. The label `none` is the source quantity `F`, and `b8'`
is the label `8^ref`. -/
abbrev ReferenceLabel := Option Label

namespace ReferenceLabel

/-- The index set `J_try = {1,2,3,4,8^ref,11,F}`. -/
def trial : Finset ReferenceLabel := {some b1,some b2,some b3,some b4,some b8',some b11,none}

/-- The outputs `{5,6,7,9,10,12,13'}`. -/
def outputs : Finset ReferenceLabel :=
  {some b5,some b6,some b7,some b9,some b10,some b12,some b13'}

/-- The index set `J_ref`. -/
def all : Finset ReferenceLabel := trial ∪ outputs

theorem card_trial : trial.card = 7 := by decide

theorem card_all : all.card = 14 := by decide

theorem all_eq : all = insert none (Label.corrected.map Function.Embedding.some) := by decide

/-- The thresholds `b_j`, with `b_{8^ref} = M²ε` and `b_F = M³ε²`. -/
def bound (M ε : ℝ) : ReferenceLabel → ℝ
  | none => M ^ 3 * ε ^ 2
  | some j => Label.bound M ε j

theorem bound_pos {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (j : ReferenceLabel) : 0 < bound M ε j := by
  cases j with
  | none => exact mul_pos (pow_pos hM 3) (pow_pos hε 2)
  | some j => exact Label.bound_pos hM hε j

end ReferenceLabel

namespace ReferenceSlab

variable {c : Choices} {U : Setup c} {C_I ε : ℝ} (R : ReferenceSlab.{u} U C_I ε) {s : ℝ}
    (h₀ : 0 < s) (hs : s ≤ R.S.τ)

/-- The size `D_s(φ) = 𝔉_s(φ) + 𝔈_s(φ)`. -/
def denominator (φ : (R.S.restrict h₀ hs).M → ℝ) : ℝ≥0∞ := R.flux h₀ hs φ + R.energy h₀ hs φ

/-- The test class `𝒯_s`. -/
def Test (φ : (R.S.restrict h₀ hs).M → ℝ) : Prop :=
  SmoothScalar A₄ φ ∧ R.denominator h₀ hs φ < ⊤

/-- The norm of `A ∂φ` over the prefix. -/
def transport (φ : (R.S.restrict h₀ hs).M → ℝ) : ℝ≥0∞ :=
  eLpNorm ((R.S.restrict h₀ hs).len ((R.S.restrict h₀ hs).transportScalar φ)) 2
    (R.S.restrict h₀ hs).dM

/-- The scalar premise with the constant `c` on `[0,s]`. -/
def Premise (c : ℝ≥0) : Prop :=
  ∀ φ, R.Test h₀ hs φ → R.transport h₀ hs φ ≤ c * R.denominator h₀ hs φ

/-- The quantities `Φ_j(s)` for `0 < s`. -/
def Φ (j : ReferenceLabel) : ℝ≥0∞ :=
  match j with
  | none => (R.S.restrict h₀ hs).sourceNorm
  | some j => R.S.Φ R.phases.fixed j h₀ hs

open Classical in
/-- The source quantity `Φ_F` as a function of the time, with `Φ_F(0) = 0`. -/
def source (s : ℝ) : ℝ≥0∞ :=
  if h : 0 < s ∧ s ≤ R.S.τ then R.Φ h.1 h.2 none else 0

theorem source_eq : R.source s = R.Φ h₀ hs none := dif_pos ⟨h₀,hs⟩

theorem source_zero : R.source 0 = 0 := dif_neg fun h => h.1.false

theorem denominator_eq (φ : (R.S.restrict h₀ hs).M → ℝ) : R.denominator h₀ hs φ =
    (R.phases.fixed s h₀ hs).angular φ + (R.phases.fixed s h₀ hs).energy φ :=
  congrArg (· + _) (R.phases.sliceFlux_eq R.time h₀ hs φ)

/-- The quantity `Φ_8^ref(s)` is the infimum of the finite constants of the premise. -/
theorem scalar_eq : R.Φ h₀ hs (some b8') = ⨅ (c : ℝ≥0) (_ : R.Premise h₀ hs c), (c : ℝ≥0∞) := by
  refine iInf_congr fun c => iInf_congr_Prop ?_ fun _ => rfl
  refine forall_congr' fun φ => ?_
  rw [Test,and_imp,denominator_eq]
  rfl

/-- The infimum is admissible: a bound of `Φ_8^ref(s)` is the premise with this constant. In
particular tests with `D_s = 0` have zero left side. -/
theorem premise_iff {c : ℝ≥0} : R.Premise h₀ hs c ↔ R.Φ h₀ hs (some b8') ≤ c := by
  refine Iff.trans ?_ Slab.scalarConstant_le.symm
  refine forall_congr' fun φ => ?_
  rw [Test,and_imp,denominator_eq]
  rfl

/-- A finite infimum is itself admissible. -/
theorem scalar_admissible (h : R.Φ h₀ hs (some b8') < ⊤) {φ : (R.S.restrict h₀ hs).M → ℝ}
    (hφ : R.Test h₀ hs φ) :
    R.transport h₀ hs φ ≤ R.Φ h₀ hs (some b8') * R.denominator h₀ hs φ := by
  have hN := hφ.2
  rw [denominator_eq] at hN ⊢
  exact Slab.scalarConstant_admissible h hφ.1 hN

/-- With a positive constant the premise extends to all smooth functions, by the extended
inequality on functions with infinite `D_s`. -/
theorem Premise.extended {R : ReferenceSlab.{u} U C_I ε} {h₀ : 0 < s} {hs : s ≤ R.S.τ} {c : ℝ≥0}
    (h : R.Premise h₀ hs c) (hc : 0 < c) {φ : (R.S.restrict h₀ hs).M → ℝ}
    (hφ : SmoothScalar A₄ φ) : R.transport h₀ hs φ ≤ c * R.denominator h₀ hs φ := by
  rw [denominator_eq]
  exact Slab.scalarConstant_extended hc ((R.premise_iff h₀ hs).mp h) hφ

/-- The dual quantities (B9) and (B10) are the time norms of the dual slice norms of the two product
arrays of the prefix. -/
theorem dual_sq : R.Φ h₀ hs (some b9) ^ 2 = ∫⁻ r in Ioo 0 s, R.S.dualAt R.S.nullA r ^ 2 ∧
    R.Φ h₀ hs (some b10) ^ 2 = ∫⁻ r in Ioo 0 s, R.S.dualAt R.S.crossA r ^ 2 := by
  constructor
  · exact (congrArg (· ^ 2) (R.S.Φ_b9 _ h₀ hs)).trans (R.S.dualNorm_sq _ _)
  · exact (congrArg (· ^ 2) (R.S.Φ_b10 _ h₀ hs)).trans (R.S.dualNorm_sq _ _)

/-- **Definition** `st:low-reference:bootstrap`. The reference bootstrap with the constant `M`: the
bounds of the seven tried quantities on every positive prefix. -/
def Bootstrap (M : ℝ) : Prop :=
  ∀ s (h₀ : 0 < s) (hs : s ≤ R.S.τ), ∀ j ∈ ReferenceLabel.trial,
    R.Φ h₀ hs j ≤ ENNReal.ofReal (ReferenceLabel.bound M ε j)

namespace Bootstrap

variable {R} {M : ℝ} (h : R.Bootstrap M)
include h

/-- The scalar premise with `β = M²ε`, for all smooth functions on a prefix. -/
theorem scalar (hM : 0 < M) (hε : 0 < ε) {φ : (R.S.restrict h₀ hs).M → ℝ}
    (hφ : SmoothScalar A₄ φ) :
    R.transport h₀ hs φ ≤ ENNReal.ofReal (M ^ 2 * ε) * R.denominator h₀ hs φ :=
  Premise.extended ((R.premise_iff h₀ hs).mpr (h s h₀ hs (some b8') (by decide)))
    (Real.toNNReal_pos.mpr (mul_pos (pow_pos hM 2) hε)) hφ

/-- The smooth potential is available on every prefix. -/
theorem potential : ∃ B, (R.S.restrict h₀ hs).SmoothPotential B ∧
    eLpNorm ((R.S.restrict h₀ hs).len ((R.S.restrict h₀ hs).grad fun a =>
      (R.S.restrict h₀ hs).setting.box (B a))) 2 (R.S.restrict h₀ hs).dM ≤
        ENNReal.ofReal (M ^ 3 * ε ^ 2) := by
  have hb := h s h₀ hs none (by decide)
  obtain ⟨B,hB⟩ := Slab.sourceNorm_available (hb.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨B,hB,(Slab.sourceNorm_eq hB).symm.trans_le hb⟩

end Bootstrap

end ReferenceSlab
end Curvature.Strategy
