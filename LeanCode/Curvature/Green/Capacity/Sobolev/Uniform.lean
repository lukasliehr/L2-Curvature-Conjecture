import Curvature.Green.Capacity.Sobolev

/-!
# Numerical bounds uniform over a family of ends

For `sc:green:AE-Sobolev`, the geometry, test, partition and
chain can all vary. Use the same numerical upper bounds and a
positive lower bound on edge volumes. The minimum with one in the
denominator also covers a singleton chain.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green.Capacity

open Harmonic (X volumeMeasure)
open Sobolev (S₃ S₃_pos)
open Hilbert.ManifoldEnergy (SobolevBound)
local notation "I" => 𝓘(ℝ,X)

structure Limits where
  ends : ℝ
  pieces : ℕ
  cubes : ℕ
  charts : ℝ
  derivative : ℝ
  length : ℝ
  comparisons : ℝ
  core : ℝ
  overlap : ℝ
  positive : 0 < overlap

namespace Limits

variable (L : Limits)

def localMax := √3 * L.length * L.comparisons^2
def volumeMax := L.comparisons^(3/2:ℝ) * L.length^3
def drift := 2 * L.cubes * L.localMax / √(min 1 L.overlap)
def chainCost := L.cubes * (L.localMax + L.drift * √L.volumeMax)
def pieceCost := L.charts^(3/2:ℝ) * (1 + L.derivative)
def constant (R₀ : ℝ) :=
  S₃ * (1 + coreCost R₀ L.ends L.chainCost L.core) * (L.pieces * L.pieceCost)

end Limits

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {N : ℕ} {R₀ Λ : ℝ} {A : AEEnds hg N R₀ Λ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {L : Limits} {P : Partition A ι} {W : Chain g κ}

structure BoundedBy (L : Limits) (P : Partition A ι) (W : Chain g κ) : Prop where
  ends : Λ ≤ L.ends
  pieces : Fintype.card (ι ⊕ Fin N) ≤ L.pieces
  cubes : Fintype.card κ ≤ L.cubes
  charts : ∀ i, P.scale i ≤ L.charts
  derivative : ∀ i, P.D i ≤ L.derivative
  length : ∀ i, (W.patch i).shape.side ≤ L.length
  comparisons : ∀ i, (W.patch i).Λ ≤ L.comparisons
  core : (volumeMeasure hg).real A.core ≤ L.core
  overlap : ∀ ij ∈ W.edges, L.overlap ≤ W.overlap hg ij

namespace BoundedBy

variable (h : BoundedBy L P W)
include h

theorem cube (i : κ) : (W.patch i).cost ≤ L.localMax := by
  have hp := (W.patch i).shape.pos
  have hΛ := (W.patch i).positive
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h.length i) (Real.sqrt_nonneg _))
    (pow_le_pow_left₀ hΛ.le (h.comparisons i) 2) (sq_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (hp.le.trans (h.length i)))

theorem largest : W.largest ≤ L.localMax :=
  Finset.sup'_le _ _ fun i _ => h.cube i

theorem overlap_lower : min 1 L.overlap ≤ W.ε hg := by
  rw [Chain.ε]
  split
  · exact Finset.le_inf' _ _ fun i hi => (min_le_right _ _).trans (h.overlap i hi)
  · exact min_le_left _ _

theorem drift : W.drift hg ≤ L.drift := by
  refine div_le_div₀ ?_ ?_ (Real.sqrt_pos.mpr (lt_min one_pos L.positive))
    (Real.sqrt_le_sqrt h.overlap_lower)
  · exact mul_nonneg (by positivity) (W.largest_pos.le.trans h.largest)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      ((Nat.sub_le _ 1).trans h.cubes)) (by norm_num : (0:ℝ) ≤ 2))
      h.largest W.largest_pos.le (by positivity)

theorem volume (i : κ) : (volumeMeasure hg).real (W.patch i).region ≤ L.volumeMax := by
  have hΛ := (W.patch i).positive.le
  exact ((W.patch i).volume_le hg).trans
    (mul_le_mul (Real.rpow_le_rpow hΛ (h.comparisons i) (by norm_num))
      (pow_le_pow_left₀ (W.patch i).shape.pos.le (h.length i) 3)
      (pow_nonneg (W.patch i).shape.pos.le _)
      (Real.rpow_nonneg (hΛ.trans (h.comparisons i)) _))

theorem chain : W.cost hg ≤ L.chainCost := by
  have hh := W.largest_pos.le.trans h.largest
  have hd := (W.drift_nonneg hg).trans h.drift
  refine le_trans (b := ∑ _i : κ, (L.localMax + L.drift * √L.volumeMax)) ?_ ?_
  · exact Finset.sum_le_sum fun i _ => add_le_add (h.cube i)
      (mul_le_mul h.drift (Real.sqrt_le_sqrt (h.volume i)) (Real.sqrt_nonneg _) hd)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.cubes) (by positivity)

theorem partition : (∑ i, P.coefficient i) ≤ L.pieces * L.pieceCost := by
  have hb (i) : P.coefficient i ≤ L.pieceCost := by
    have hl := (P.comparison i).positive.le
    exact mul_le_mul (Real.rpow_le_rpow hl (h.charts i) (by norm_num))
      (add_le_add le_rfl (h.derivative i)) (add_nonneg zero_le_one (P.D_nonneg i))
      (Real.rpow_nonneg (hl.trans (h.charts i)) _)
  have he := (P.coefficient_pos (.inr A.distinguished)).le.trans (hb _)
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)).trans
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.pieces) he)

theorem trace : traceCost R₀ Λ ≤ traceCost R₀ L.ends := by
  have hl := zero_lt_one.trans_le A.one
  have hr : 0 < R R₀ := by unfold R; linarith [A.radius]
  have hp := A.radius.trans (lower_radius _)
  have he := hl.trans_le h.ends
  unfold traceCost
  gcongr
  all_goals exact h.ends

theorem center : centerCost R₀ Λ (W.cost hg) ≤ centerCost R₀ L.ends L.chainCost := by
  have hl := (Real.rpow_nonneg (zero_le_one.trans A.one) _).trans (traceCost_lower A.radius A.one)
  exact add_le_add (mul_le_mul h.trace (add_le_add h.chain le_rfl)
    (add_nonneg (W.cost_nonneg hg) zero_le_one) (hl.trans h.trace))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans A.one)
      h.ends (by norm_num)) (Real.sqrt_nonneg _))

theorem local_bound : Partition.localCost A W ≤ coreCost R₀ L.ends L.chainCost L.core := by
  have h₀ := centerCost_nonneg A.radius A.one (W.cost_nonneg hg)
  exact add_le_add h.chain (mul_le_mul
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h.core) (Real.sqrt_nonneg _))
    h.center h₀ (by positivity))

theorem constant : P.constant W ≤ L.constant R₀ := by
  have hc := Partition.localCost_nonneg A W
  exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl h.local_bound) S₃_pos.le)
    h.partition (Finset.sum_nonneg fun i _ => (P.coefficient_pos i).le)
    (mul_nonneg S₃_pos.le (add_nonneg zero_le_one (hc.trans h.local_bound)))

theorem uniform (hs : A.core ∪ closure A.band ⊆ W.region) :
    0 < L.constant R₀ ∧ SobolevBound hg (L.constant R₀) := by
  have hh := (P.constant_pos W).trans_le h.constant
  exact ⟨hh,hh.le,fun t => ((P.sobolev W hs).2 t).trans
    (mul_le_mul_of_nonneg_right h.constant ENNReal.toReal_nonneg)⟩

end BoundedBy
end Curvature.Green.Capacity
