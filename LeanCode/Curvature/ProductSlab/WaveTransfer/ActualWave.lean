import Curvature.ProductSlab.ShortWave.Result
import Curvature.ProductSlab.WaveTransfer.Short

/-!
# The completed representation of an actual entry

For Lemma `st:fd180-2:representation`. On the full interval `[0,S]` of short data the conclusions of
Theorem `st:a25-short-atoms:wave` for a smooth entry U are stated with the initial state
`(U,TU)(0)`, the source `F = □U`, the cap norm and the source norm of the common chart, and any
number C above the constant of that theorem. The radial and the paired data have the same budget.
-/

open Filter MeasureTheory Module Set Manifold IsManifold TopologicalSpace
open scoped ContDiff Distributions Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open FixedPhase (birthMeasure capLabels)
open Impulse (ShortChart ShortData shrink shrink_ae windowIn windowLeft)
open Optical.NormalizedPhase.Interval
open Restart.Completed (Graph HomOne ofFunction)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S : ℝ} {D : Data S} {Λ K ε M η N : ℝ} {H : ShortChart D Λ K ε M η N} {C_S Kb : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]

/-- The completed representation of an entry U over `[0,S]` for one strongly measurable version g of
the corrected source. The state is `z = (U,TU)(0)`, the source is `F = □U`, and C is a number above
the constant of Theorem `st:a25-short-atoms:wave`. -/
structure ActualWave (P : ShortData H C_S Kb X) (C : ℝ) (φ : D.full.J × Space → ℝ)
    (y : C(Icc 0 S, Graph (chartWeight η))) (F : HomForcing 0 S) (g : ℝ → HomOne) : Prop where
  /-- All conclusions of Theorem `st:a25-short-atoms:wave` on `[0,S]`. -/
  entry : EntryWave P φ y F D.full g
  /-- The path is the completed wave from `(z,F)`. -/
  solution : y = P.solution D.full (y (zeroCap D)) F
  /-- `𝓔(U) + ‖dU‖_{L²L⁷} + P(U) ≤ C(‖z‖_{*,0} + √S‖F‖)`. -/
  total : D.entryEnergy D.full φ + D.mixed D.full 2 7 (gradLen (D.setting D.full) φ) +
      ENNReal.ofReal (P.signedBudget D.full (y (zeroCap D)) g) ≤
    ENNReal.ofReal (C * (H.chart.cap (zeroCap D) (y (zeroCap D)) + √S * H.chart.srcNorm F))
  /-- `P(U) ≤ C(‖z‖_{*,0} + √S‖F‖)`. -/
  budget : P.signedBudget D.full (y (zeroCap D)) g ≤
    C * (H.chart.cap (zeroCap D) (y (zeroCap D)) + √S * H.chart.srcNorm F)
  /-- The norm Y of the path is the one of the classical derivatives of U. -/
  classical : D.pathY D.full y = D.Y D.full φ
  /-- `Y(U) ≤ 10⁶K²(‖z‖_{*,0} + ‖F‖)`. -/
  bound : D.Y D.full φ ≤ ENNReal.ofReal
    (10 ^ 6 * K ^ 2 * (H.chart.cap (zeroCap D) (y (zeroCap D)) + H.chart.srcNorm F))
  /-- The norm of the source with the classical derivatives of `□U`. -/
  source : ENNReal.ofReal (H.chart.srcNorm F) =
    D.total D.full 2 (gradLen (D.setting D.full) ((D.setting D.full).box φ))
  /-- The radial data of Definition `st:fm178-1:signed-data` with this budget. -/
  radial : ∃ Q : Recovery.SignedData H.signedPhases (D.vol D.full)
      (fun i q => (D.setting D.full).e i.succ q) (Icc 0 S) (Icc 0 S) φ,
    Q.labels = capLabels D.full ∧ Q.budget = P.signedBudget D.full (y (zeroCap D)) g
  /-- The paired birth data of Definition `st:fm163-1:birth-data` with the same budget. -/
  paired : P.atoms.BirthRepresentation (ofFunction volume (openStrip 0 S) (lift φ))
      (P.pairs D.full (y (zeroCap D)) g) ∧
    Integrable (fun γ => P.atoms.budget (P.pairs D.full (y (zeroCap D)) g γ)) (birthMeasure S) ∧
    ∫ γ, P.atoms.budget (P.pairs D.full (y (zeroCap D)) g γ) ∂birthMeasure S =
      P.signedBudget D.full (y (zeroCap D)) g

theorem chartConstant_eq (K : ℝ) : chartConstant K = 10 ^ 6 * K ^ 2 := by
  rw [chartConstant,C₁]
  ring

theorem shrink_full (D : Data S) (F : HomForcing 0 S) : shrink D.full.sub F = F :=
  Lp.ext (shrink_ae D.full.sub F)

/-- The cap norm of short data is the one of the common chart. -/
theorem cap_chart (P : ShortData H C_S Kb X) (t : Icc (0:ℝ) S) (z : Graph (chartWeight η)) :
    P.impulse.cap t z = H.chart.cap t z :=
  (ENNReal.ofReal_eq_ofReal_iff (apply_nonneg _ _) (apply_nonneg _ _)).mp
    ((P.cap_eq t z).trans (H.chart.cap_eq H.pos t z).symm)

section Bounds

variable {P : ShortData H C_S Kb X} {C : ℝ} {φ : D.full.J × Space → ℝ}
  {y : C(Icc 0 S, Graph (chartWeight η))} {F : HomForcing 0 S} {g : ℝ → HomOne}

theorem shortWave_nonneg (P : ShortData H C_S Kb X) :
    0 ≤ shortWaveConstant K Kb P.C_i P.M_n :=
  mul_nonneg (add_nonneg (entryConstant_nonneg H.chart.cut.one_le)
    (mul_nonneg (mul_nonneg (by positivity) P.C_i_nonneg)
      (add_nonneg zero_le_one (atomConstant_nonneg Kb)))) (zero_le_one.trans (le_max_left _ _))

theorem corrected_full (P : ShortData H C_S Kb X) (y : C(Icc 0 S, Graph (chartWeight η)))
    (F : HomForcing 0 S) : P.corrected D.full (leftOf D.full y,shrink D.full.sub F) =
      P.corrected D.full (y (zeroCap D),F) :=
  congrArg (fun G : HomForcing 0 S => P.corrected D.full (y (zeroCap D),G)) (shrink_full D F)

/-- The source norm with the classical derivatives of `□U`. -/
theorem actual_source (e : Entry D.toFramed φ y F) : ENNReal.ofReal (H.chart.srcNorm F) =
    D.total D.full 2 (gradLen (D.setting D.full) ((D.setting D.full).box φ)) :=
  (H.chart.srcNorm_eq F).trans ((congrArg (fun G : HomForcing 0 S => D.homNorm D.full G)
    (shrink_full D F)).symm.trans (e.source_norms D.full).1)

theorem actual_nonneg (y : C(Icc 0 S, Graph (chartWeight η))) (F : HomForcing 0 S) :
    0 ≤ H.chart.cap (zeroCap D) (y (zeroCap D)) + √S * H.chart.srcNorm F :=
  add_nonneg (apply_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg _ _))

/-- The sum of the three bounds with the factor `√S`. -/
theorem actual_total (hC : shortWaveConstant K Kb P.C_i P.M_n ≤ C)
    (e : Entry D.toFramed φ y F) (hw : EntryWave P φ y F D.full g) :
    D.entryEnergy D.full φ + D.mixed D.full 2 7 (gradLen (D.setting D.full) φ) +
      ENNReal.ofReal (P.signedBudget D.full (y (zeroCap D)) g) ≤ ENNReal.ofReal
        (C * (H.chart.cap (zeroCap D) (y (zeroCap D)) + √S * H.chart.srcNorm F)) := by
  refine (hw.estimate _ (.inl rfl)).trans ?_
  refine le_trans (le_of_eq ?_)
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (actual_nonneg (H := H) y F)))
  rw [ENNReal.ofReal_mul (shortWave_nonneg P),ENNReal.ofReal_add (apply_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg _ _)),ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    actual_source (H := H) e]
  refine congrArg (ENNReal.ofReal (shortWaveConstant K Kb P.C_i P.M_n) * ·)
    (congrArg₂ (· + ·) (congrArg ENNReal.ofReal (cap_chart P (zeroCap D) (y (zeroCap D)))) ?_)
  exact congrArg (fun r : ℝ => ENNReal.ofReal √r *
    D.total D.full 2 (gradLen (D.setting D.full) ((D.setting D.full).box φ))) (sub_zero S)

/-- The bound of Y with the constant `10⁶K²`. -/
theorem actual_bound (e : Entry D.toFramed φ y F) (hw : EntryWave P φ y F D.full g) :
    D.Y D.full φ ≤ ENNReal.ofReal
      (10 ^ 6 * K ^ 2 * (H.chart.cap (zeroCap D) (y (zeroCap D)) + H.chart.srcNorm F)) := by
  refine hw.wave.2.2.trans (le_of_eq ?_)
  rw [← chartConstant_eq K,ENNReal.ofReal_mul (zero_le_one.trans
    (one_le_chartConstant H.chart.cut.one_le)),ENNReal.ofReal_add (apply_nonneg _ _)
    (apply_nonneg _ _),actual_source (H := H) e]
  exact congrArg (fun r : ℝ => ENNReal.ofReal (chartConstant K) * (ENNReal.ofReal r +
    D.total D.full 2 (gradLen (D.setting D.full) ((D.setting D.full).box φ))))
      (cap_chart P (zeroCap D) (y (zeroCap D)))

theorem comp_full (y : C(Icc 0 S, Graph (chartWeight η))) : y.comp (windowIn D.full) = y :=
  ContinuousMap.ext fun _ => rfl

/-- The path is the completed wave over the full interval, with the classical norm Y. -/
theorem actual_solution (hw : EntryWave P φ y F D.full g) :
    y = P.solution D.full (y (zeroCap D)) F ∧ D.pathY D.full y = D.Y D.full φ := by
  obtain ⟨w₁,w₂,-⟩ := hw.wave
  constructor
  · exact (comp_full y).symm.trans (w₁.trans (congrArg
      (fun G : HomForcing 0 S => P.solution D.full (y (zeroCap D)) G) (shrink_full D F)))
  · exact (congrArg (D.pathY D.full) (comp_full y)).symm.trans w₂

/-- The conclusions of Theorem `st:a25-short-atoms:wave` on `[0,S]` give the representation. -/
theorem EntryWave.actual (hw : EntryWave P φ y F D.full g)
    (hC : shortWaveConstant K Kb P.C_i P.M_n ≤ C) (e : Entry D.toFramed φ y F) :
    ActualWave P C φ y F g where
  entry := hw
  solution := (actual_solution hw).1
  total := actual_total hC e hw
  budget := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ((shortWave_nonneg P).trans hC)
    (actual_nonneg (H := H) y F))).mp (le_add_self.trans (actual_total hC e hw))
  classical := (actual_solution hw).2
  bound := actual_bound e hw
  source := actual_source (H := H) e
  radial := hw.signed
  paired := ⟨hw.full rfl rfl,hw.series.paired_budget⟩

end Bounds

/-- On the full interval the corrected source of an entry has a strongly measurable version on the
time line, and the completed representation holds for each version. -/
theorem actual_wave (P : ShortData H C_S Kb X) {C : ℝ}
    (hC : shortWaveConstant K Kb P.C_i P.M_n ≤ C) {φ : D.full.J × Space → ℝ}
    {y : C(Icc 0 S, Graph (chartWeight η))} {F : HomForcing 0 S} (e : Entry D.toFramed φ y F) :
    (∃ g, StronglyMeasurable g ∧
      g =ᵐ[stripTime 0 S] P.corrected D.full (y (zeroCap D),F)) ∧
    ∀ g, StronglyMeasurable g → g =ᵐ[stripTime 0 S] P.corrected D.full (y (zeroCap D),F) →
      ActualWave P C φ y F g := by
  have h := (short_wave P e D.full).2.2.2.2
  rw [corrected_full P y F] at h
  exact ⟨h.1,fun g hg he => (h.2 g hg he).actual hC e⟩

end Curvature.ProductSlab
