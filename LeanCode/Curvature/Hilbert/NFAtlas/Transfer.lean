import Curvature.Hilbert.NFAtlas.Transfer.Chart
import Curvature.Hilbert.NFLapse

/-!
# Uniform chart bounds for the second form and the lapse jets

Lemma `st:hilbert-b:nf-atlas`, preceding the metric derivative
induction. Only the packet through order `q+3` enters the bound.
There is no bound on the number of charts in this transfer.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse.NFAtlas

open Harmonic (X volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
universe u

namespace Transfer

/-- A common intrinsic bound on the two lists of fields. -/
def bound (q : ℕ) (W : ℝ) :=
  max (max W (point (sobolev W) W))
    (∑ j ∈ Finset.range (q+2), (lapseTwo (sobolev W) W j + lapseSup (sobolev W) W j))

variable {q : ℕ} {W : ℝ}

theorem bound_ge (q : ℕ) (W : ℝ) : W ≤ bound q W :=
  le_max_of_le_left (le_max_left _ _)

theorem lapse_le (hW : 1 ≤ W) {j : ℕ} (hj : j ≤ q+1) :
    lapseTwo (sobolev W) W j ≤ bound q W ∧ lapseSup (sobolev W) W j ≤ bound q W := by
  have hw := zero_le_one.trans hW
  have hs : 0 ≤ sobolev W := mul_nonneg hw (Real.sqrt_nonneg _)
  have he : lapseTwo (sobolev W) W j + lapseSup (sobolev W) W j ≤ bound q W := by
    refine le_max_of_le_right (Finset.single_le_sum (f := fun m =>
      lapseTwo (sobolev W) W m + lapseSup (sobolev W) W m) ?_ (Finset.mem_range.mpr ?_))
    · exact fun m _ => add_nonneg (lapseTwo_nonneg _ hw m) (lapseSup_nonneg hs hw m)
    · omega
  exact ⟨(le_add_of_nonneg_right (lapseSup_nonneg hs hw j)).trans he,
    (le_add_of_nonneg_left (lapseTwo_nonneg _ hw j)).trans he⟩

theorem cost_ge (q : ℕ) (hW : 1 ≤ W) : 1 ≤ cost q W (bound q W) := by
  have hs : 1 ≤ scale W := Real.one_le_exp_iff.mpr (by nlinarith [sq_nonneg W])
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow
    (one_le_mul_of_one_le_of_one_le hW hs) (by positivity)) (one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hW (by norm_num)) (hW.trans (bound_ge q W)))

variable {M : Type u} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} {F : Family A 0 d 0}

theorem apply (h : F.Limited q W) : Inputs F q (cost q W (bound q W)) := by
  have hB := (zero_le_one.trans h.one).trans (bound_ge q W)
  have he {j : ℕ} (hj : j ≤ q+3) : F.Q j ≤ W := (F.Q_mono hj).trans h.order
  intro t ht i
  constructor
  · intro j hj
    refine bounded t ht i h (by omega : 2+j ≤ q+3) (F.kt t ht j) hB ?_ ?_
    · intro x
      refine (F.k_point t ht j x).trans (le_max_of_le_left (le_max_of_le_right ?_))
      have hs := F.S_nonneg
      have hw := hs.trans (sobolev_le h)
      have hd : F.pointCost ≤ sobolev W + 4*(sobolev W)^2 := by
        unfold Family.pointCost
        have := sobolev_le h
        gcongr
      exact mul_le_mul hd (he (j := j+1) (by omega)) (F.Q_nonneg _) (by positivity)
    · exact (F.k_two t ht j).trans (ENNReal.ofReal_le_ofReal
        ((he (j := j-1) (by omega)).trans (bound_ge _ _)))
  · intro j h₁ hj
    obtain ⟨hl,hu⟩ := lapse_le h.one hj
    refine bounded t ht i h (by omega : j ≤ q+3) (F.nt t ht j) hB ?_ ?_
    · exact fun x => (F.n_point t ht h₁ x).trans ((lapseSup_mono F.S_nonneg
        (F.Q_nonneg _) (sobolev_le h) (he (by omega)) j).trans hu)
    · exact (F.n_two t ht h₁).trans (ENNReal.ofReal_le_ofReal ((lapseTwo_mono F.S_nonneg
        (F.Q_nonneg _) (sobolev_le h) (he (by omega)) j).trans hl))

end Transfer

theorem inputs (q : ℕ) {W : ℝ} (hW : 1 ≤ W) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
      [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
      {N : ℕ} {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0), F.Limited q W → Inputs F q B :=
  ⟨_,Transfer.cost_ge q hW,fun _ h => Transfer.apply h⟩

end Curvature.ClassicalLapse.NFAtlas
