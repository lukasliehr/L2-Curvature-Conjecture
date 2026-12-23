import Curvature.LowReference.Bilinear.Result
import Curvature.LowReference.Forcing.LapseInput
import Curvature.LowReference.Improvement.Entries
import Curvature.LowReference.Improvement.Sizes
import Curvature.Recovery.Budgets.Prefix

/-!
# The retained short datum and the representation of the potential

Step 1 of Lemma `st:fd180-2:uniform`. The core data and the band bounds of a prefix with its error
record give one short datum on `[0,S]`. Each of the 18 independent entries U of the potential has
the completed representation over this datum. It uses the graph path of the remainder lemma and only
the first conclusion of the forcing lemma, `‖□U‖_𝔉 ≤ Mm²`. The budgets have the sum
`P_B ≤ 18C_wave(C_zε + Mm²)`, and they are the budgets of the radial data of the entries.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Aggregation.AssembledError (ErrorRecord)
open Initial.Annulus (Parameters)
open LowReference.CapBands (bandCost prefix_bands)
open LowReference.CapCore (prefix_core recordProduct)
open Optical.NormalizedPhase.Interval
open ProductSlab (ActualWave HomForcing cauchyConstant chartOf chartWeight shortWaveConstant
  zeroCap)
open ProductSlab.Impulse (ShortChart ShortData)
open Recovery.Budgets (ShortDatum)
open Restart.Completed (Graph HomOne)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The wave product of the reference product of a record is the one of its geometry. -/
theorem Record.reference_wave {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε) :
    N.reference.wave = N.datum.geometry.labelled := rfl

/-- One short datum of the prefix at comparison two, `K = C_S = K_W`, the weight of the record and
`N_n = C_Lm`, with the completed representations of the 18 independent entries of the potential. The
graph norms of the entries at the cap 0 have the sum at most `C_zε`. -/
structure Prefix.Representation {Q : PrefixChoices p} {M d ε : ℝ} (N : Prefix.{u} Q M d ε)
    (K_R C_L Cz : ℝ) where
  Space : Type
  [normed : NormedAddCommGroup Space]
  [space : NormedSpace ℂ Space]
  [complete : CompleteSpace Space]
  [separable : SeparableSpace Space]
  chart : ShortChart N.record.datum.geometry.labelled 2 Q.wave.K ε M Q.wave.η (C_L * (M * ε))
  data : ShortData chart Q.wave.K Q.atomBound Space
  entries : data.atoms.A = N.record.datum.geometry.labelled.entriesAt
  profile : data.atoms.ψ = Q.low.profile
  constant_U : data.impulse.C_U = 3 * 10 ^ 6 * Q.wave.K ^ 2
  constant_I : data.impulse.C_I ≤ Q.capBound
  residual : data.alpha = Q.residualCost K_R * (M * ε)
  first : data.impulse.C_U ^ 2 * data.impulse.C_I * data.alpha ≤ 1 / 2
  wave_le : shortWaveConstant Q.wave.K Q.atomBound data.C_i data.M_n ≤ Q.waveBound
  y : Fin 3 × Pair → C(Icc 0 N.record.S, Graph (chartWeight Q.wave.η))
  F : Fin 3 × Pair → HomForcing 0 N.record.S
  g : Fin 3 × Pair → ℝ → HomOne
  wave : ∀ a, ActualWave data Q.waveBound (N.record.potentials a ∘ incl) (y a) (F a) (g a)
  initial : ∑ a, chart.chart.cap (zeroCap N.record.datum.geometry.labelled)
    (y a (zeroCap N.record.datum.geometry.labelled)) ≤ Cz * ε
  source : ∀ a, chart.chart.srcNorm (F a) ≤ M * (M * ε) ^ 2

attribute [instance] Prefix.Representation.normed Prefix.Representation.space
  Prefix.Representation.complete Prefix.Representation.separable

section Existence

variable {Q : PrefixChoices p} {M d ε K_R C_L Cz C₃ : ℝ}

/-- Step 1 of Lemma `st:fd180-2:uniform`. The three numerical tests are `N_n ≤ 1`, `K_Rη ≤ 1` and
`αJ ≤ 1/2`. No bound of a quadratic product occurs among the hypotheses. -/
theorem Prefix.exists_representation (N : Prefix.{u} Q M d ε)
    (E : ErrorRecord (recordProduct N.record) K_R N.record.q.η) (hL₁ : 1 ≤ C_L)
    (hL : N.record.LeafBounds C_L) (h₂ : N.RemainderBounds Cz) (h₃ : N.record.ForcingBounds C₃)
    (t₁ : C_L * (M * ε) ≤ 1) (t₂ : K_R * N.record.q.η ≤ 1)
    (t₃ : Q.residualCost K_R * (M * ε) * Q.testCost ≤ 1 / 2) :
    Nonempty (N.Representation K_R C_L Cz) := by
  have hm : 0 < M * ε := N.record.q.m_pos
  have h₀ : 0 ≤ C_L * (M * ε) := mul_nonneg (zero_le_one.trans hL₁) hm.le
  have hs : N.optical.wave.chart.cut.whole.slope ≤ ENNReal.ofReal (C_L * (M * ε)) :=
    N.optical.slope_le hL
  obtain ⟨-,-,hU,X,_,_,P,-,-,hP,hI⟩ := prefix_core N E
  have hα : P.α = Q.residualCost K_R * (M * ε) := by
    rw [hP,PrefixChoices.residualCost]
    change √2 * K_R * (Q.C₀ * (M * ε)) = _
    ring
  have ht : P.α * max 1 (max (cauchyConstant Q.wave.K ^ 2 * Q.capBound)
      (2 * √2 * cauchyConstant Q.wave.K * Q.capBound * (1 + Q.wave.K))) ≤ 1 / 2 := by
    rw [hα]
    exact t₃
  obtain ⟨-,-,-,_,D,-,q₂,q₃,-,q₅,q₆,q₇,q₈,-,q₁₀,hw⟩ :=
    P.actual_representation Q.one_le_capBound hI Q.wave.one_le h₀ t₁
      (fun t ht v => N.optical.sobolev ht v) hs ((prefix_bands N E t₂).2.1 h₀ hs) ht
  obtain ⟨y,hy,hi⟩ := h₂.path
  choose F hF using fun a : Fin 3 × Pair => h₃.source a.1 a.2.val.1 a.2.val.2
  have he (a : Fin 3 × Pair) := N.record.wave_entry (hy a) (hF a).realizes
  choose g hg using fun a => (hw _ (y a) (F a) (he a)).1
  exact ⟨{
    Space := X.Pairs
    chart := chartOf N.optical.wave h₀ hs
    data := D
    entries := q₃
    profile := q₂
    constant_U := q₅.trans hU
    constant_I := q₆.trans_le hI
    residual := q₇.trans hα
    first := q₈
    wave_le := q₁₀
    y := y
    F := F
    g := g
    wave := fun a => (hw _ (y a) (F a) (he a)).2 (g a) (hg a).1 (hg a).2
    initial := hi
    source := fun a => (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (zero_le_one.trans N.one_le) (sq_nonneg _))).mp
        ((N.optical.wave.chart.srcNorm_eq (F a)).trans_le (hF a).size) }⟩

end Existence

namespace Prefix.Representation

variable {Q : PrefixChoices p} {M d ε K_R C_L Cz : ℝ} {N : Prefix.{u} Q M d ε}
    (R : N.Representation K_R C_L Cz)

/-- The retained short datum in the form of `st:fd179-1:prefix`, field (2). -/
def short : ShortDatum.{0} N.record.reference.wave Q.waveBound where
  Space := R.Space
  chart := R.chart
  data := R.data
  first := R.first
  wave_le := R.wave_le

/-- The budget `P(U)` of the entry with the label a. -/
def budget (a : Fin 3 × Pair) : ℝ := R.data.signedBudget N.record.datum.geometry.labelled.full
  (R.y a (zeroCap N.record.datum.geometry.labelled)) (R.g a)

/-- The representation supplies the radial data of the entry with the same budget. -/
theorem exists_radial (a : Fin 3 × Pair) :
    ∃ X : N.record.datum.geometry.RadialData (N.record.potentials a), X.budget = R.budget a := by
  obtain ⟨X,-,h⟩ := (R.wave a).radial
  exact ⟨X,h⟩

/-- The radial data of the entry with the label a. -/
def radial (a : Fin 3 × Pair) : N.record.datum.geometry.RadialData (N.record.potentials a) :=
  (R.exists_radial a).choose

theorem radial_budget (a : Fin 3 × Pair) : (R.radial a).budget = R.budget a :=
  (R.exists_radial a).choose_spec

theorem cap_nonneg (a : Fin 3 × Pair) :
    0 ≤ R.chart.chart.cap (zeroCap N.record.datum.geometry.labelled)
      (R.y a (zeroCap N.record.datum.geometry.labelled)) := apply_nonneg _ _

/-- The estimate `P_B = ∑_U P(U) ≤ 18C_wave(C_zε + Mm²)`. -/
theorem budget_sum (hz : 0 ≤ Cz) :
    ∑ a, (R.radial a).budget ≤ 18 * Q.waveBound * (Cz * ε + M * (M * ε) ^ 2) := by
  have hW : 0 ≤ Q.waveBound := zero_le_one.trans Q.one_le_waveBound
  have hε : 0 ≤ ε := N.record.scale.1.le
  have hS : √N.record.S ≤ 1 := Real.sqrt_le_one.mpr N.record.length.2
  have hq : 0 ≤ M * (M * ε) ^ 2 := mul_nonneg (zero_le_one.trans N.one_le) (sq_nonneg _)
  have h (a : Fin 3 × Pair) : (R.radial a).budget ≤ Q.waveBound *
      (R.chart.chart.cap (zeroCap N.record.datum.geometry.labelled)
        (R.y a (zeroCap N.record.datum.geometry.labelled)) + M * (M * ε) ^ 2) := by
    rw [R.radial_budget a]
    refine (R.wave a).budget.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hW)
    exact (mul_le_of_le_one_left (apply_nonneg _ _) hS).trans (R.source a)
  refine (Finset.sum_le_sum fun a _ => h a).trans ?_
  have hc : (Finset.univ : Finset (Fin 3 × Pair)).card = 18 := by
    rw [Finset.card_univ]
    exact Strategy.Slab.card_potential
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,hc,nsmul_eq_mul]
  have h₁ : ∑ a, R.chart.chart.cap (zeroCap N.record.datum.geometry.labelled)
      (R.y a (zeroCap N.record.datum.geometry.labelled)) ≤ Cz * ε := R.initial
  have h₂ : 0 ≤ Cz * ε := mul_nonneg hz hε
  calc _ ≤ Q.waveBound * (18 * (Cz * ε + M * (M * ε) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hW
        push_cast
        linarith
    _ = _ := by ring

include R in
/-- The bound of the classical derivatives of the entries with `C_Y = 10⁶K_W²C_z`. -/
theorem classical_le (hz : 1 ≤ Cz) (a : Fin 3 × Pair) :
    N.record.datum.geometry.labelled.Y N.record.datum.geometry.labelled.full
      (N.record.potentials a ∘ incl) ≤
        ENNReal.ofReal (10 ^ 6 * Q.wave.K ^ 2 * Cz * (ε + M * (M * ε) ^ 2)) := by
  refine (R.wave a).bound.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc (10 ^ 6 * Q.wave.K ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hq : 0 ≤ M * (M * ε) ^ 2 := mul_nonneg (zero_le_one.trans N.one_le) (sq_nonneg _)
  have h₁ := (Finset.single_le_sum (fun b _ => R.cap_nonneg b) (Finset.mem_univ a)).trans R.initial
  have h₂ := (R.source a).trans (le_mul_of_one_le_left hq hz)
  rw [mul_add]
  exact add_le_add h₁ h₂

end Prefix.Representation

end Curvature.NormalRecord
