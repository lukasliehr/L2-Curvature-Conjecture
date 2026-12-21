import Curvature.Graph.Ambient.Ordered

/-!
# Weighted envelopes from the second spacetime jet

Lemma `st:fd030-3:ambient`. A single local square mass controls
each time maximum. Its supremum and integral use the same slice
bounds. The result is uniform in the Euclidean target, the strip
width, the domain, and the continuous path with the given drift.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap
noncomputable section

namespace Curvature.Graph.Ambient
open Weighted (X)
open Sobolev (Domain axis directional MultiIndex coordinateDirections Hs)
open Einstein (point spacetime)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Weighted (weight weight_pos weight_ge_one)

local notation "F" => Einstein.X

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : F → V} {Y : ℝ × X → X} {D : Set X} {a T β S : ℝ} {j n : ℕ} {N : ℕ → ℝ}

def budget (a : ℝ) (n : ℕ) (S : ℝ) (N : ℕ → ℝ) :=
  totalCost a n S N + volume (ball (0:X) 2) * totalCost a n S N

theorem budget_finite (a : ℝ) (n : ℕ) (S : ℝ) (N : ℕ → ℝ) : budget a n S N < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨totalCost_finite _ _ _ _,
    ENNReal.mul_lt_top measure_ball_lt_top (totalCost_finite _ _ _ _)⟩

def cost (a : ℝ) (j : ℕ) (_β : ℝ) (n : ℕ) (S : ℝ) (N : ℕ → ℝ) :=
  orderedCost a j n * Real.sqrt (budget a n S N).toReal

theorem cost_nonneg (a : ℝ) (j : ℕ) (β : ℝ) (n : ℕ) (S : ℝ) (N : ℕ → ℝ) :
    0 ≤ cost a j β n S N := mul_nonneg (orderedCost_nonneg _ _ _) (Real.sqrt_nonneg _)

theorem cost_congr (a : ℝ) (j : ℕ) (β : ℝ) (n : ℕ) (S : ℝ)
    {N N' : ℕ → ℝ} (h : ∀ i, 2 ≤ i → i ≤ 2+n → N i = N' i) :
    cost a j β n S N = cost a j β n S N' := by
  have he : sliceCost n S N = sliceCost n S N' := by
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => ?_)
    rw [h (2+k) (by omega) (by have := Finset.mem_range.mp hk; omega)]
  simp only [cost,budget,totalCost,he]

theorem from_mass {f : X → ℝ} {M : X → ℝ≥0∞} {B : ℝ≥0∞} {C : ℝ}
    (hD : MeasurableSet D) (hc : 0 ≤ C) (hb : B < ⊤) (hp : ∀ x, M x ≤ B)
    (hi : (∫⁻ x, M x) ≤ B)
    (h : ∀ x ∈ D, ‖f x‖ ≤ C * Real.sqrt (M x).toReal) :
    (∀ x ∈ D, f x ≤ C * Real.sqrt B.toReal) ∧
    eLpNorm f 2 (volume.restrict D) ≤ ENNReal.ofReal (C * Real.sqrt B.toReal) := by
  constructor
  · intro x hx
    exact (le_abs_self _).trans ((h x hx).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (ENNReal.toReal_mono hb.ne (hp x))) hc))
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [square_integral,ENNReal.ofReal_mul hc,mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hb.ne]
  have hi' : (∫⁻ x in D, M x) ≤ B :=
    (lintegral_mono' Measure.restrict_le_self (le_refl M)).trans hi
  refine le_trans ?_ (mul_le_mul_right hi' _)
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  have he := ENNReal.ofReal_le_ofReal (h x hx)
  rw [ofReal_norm,ENNReal.ofReal_mul hc] at he
  refine (pow_le_pow_left₀ zero_le he 2).trans_eq ?_
  rw [mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ((hp x).trans_lt hb).ne]

theorem envelope [FiniteDimensional ℝ V]
    (ha : 0 < a) (hj : 2 ≤ j) (hβ : β ∈ Ico (0:ℝ) 1)
    (hn : ((j-2+3:ℕ):ℝ)/(1-β) < n) (_hS : 0 ≤ S)
    (_hN : ∀ i, 2 ≤ i → i ≤ 2+n → 0 ≤ N i) (hQ : ContDiffOn ℝ ∞ Q (openSlab a))
    (h₂ : ∀ t ∈ Icc (-(a/2)) (a/2), eLpNorm
      (fun x => weight x • jet 2 Q (point t x)) 2 volume ≤ ENNReal.ofReal S)
    (hh : ∀ i, 2 ≤ i → i ≤ 2+n → ∀ t ∈ Icc (-(a/2)) (a/2),
      eLpNorm (fun x => jet i Q (point t x)) 2 volume ≤ ENNReal.ofReal (N i))
    (hD : IsOpen D) (hT : T ∈ Ioc 0 (a/4)) (hY : ContinuousOn Y (Icc (-T) T ×ˢ D))
    (hd : ∀ t ∈ Icc (-T) T, ∀ x ∈ D, ‖Y (t,x)-x‖ ≤ 1/32) :
    ContinuousOn (maximum j Q Y T) D ∧
    (∀ x ∈ D, weight x ^ β * maximum j Q Y T x ≤ cost a j β n S N) ∧
    eLpNorm (fun x => weight x ^ β * maximum j Q Y T x) 2 (volume.restrict D) ≤
      ENNReal.ofReal (cost a j β n S N) := by
  have hi := total ha hQ h₂ hh
  have hp (x : X) := (mass_le a n Q x).trans hi
  refine ⟨maximum_continuous j hQ hT hY,?_⟩
  apply from_mass (M := mass a n Q) hD.measurableSet
    (orderedCost_nonneg a j n) (budget_finite a n S N)
    (fun x => (hp x).trans le_self_add)
  · rw [mass_integral n ha hQ]
    exact (mul_le_mul_right hi _).trans le_add_self
  intro x hx
  obtain ⟨t,ht,he,_⟩ := attained j hQ hT hY hx
  rw [he,Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (weight_pos x).le _) (norm_nonneg _))]
  exact ordered ha hj hβ hn hQ ((hp x).trans_lt (totalCost_finite _ _ _ _))
    (near_path ha hT ht (hd t ht x hx))

end Curvature.Graph.Ambient
