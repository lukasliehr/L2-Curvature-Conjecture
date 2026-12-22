import Curvature.Exterior.Momentum.Equation
import Curvature.Exterior.Momentum.Increment

/-!
# Uniform higher momentum bounds with position fixed at the terminal time

For `st:fd094-2:higher-momentum` use one increasing sequence of
constants for the positive derivative orders and the final momentum
increment. This choice also includes the order-zero bound on the defect.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Exterior.Momentum

open Angular (Space)
open RoundJets (W Index position position_jets position_first)
open PhysicalRays (Family Rays)
open Optical.JetProducts (term)

set_option synthInstance.maxSize 3072

variable {Λ R R₀ S t s L H ε K : ℝ} {d : ScaledPhase Λ R R₀ S}
    {X P : Family} {c : Index} {w : W} {j m n : ℕ}

def A (j : ℕ) := if j = 1 then 2 else (position_jets j).choose

theorem A_nonneg (j : ℕ) : 0 ≤ A j := by
  unfold A
  split
  · norm_num
  exact zero_le_one.trans (position_jets j).choose_spec.1

theorem chart_bound (hw : w ∈ domain) (c : Index) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y : W => position c y.snd) w‖ ≤ A j := by
  unfold A
  split
  · subst j
    rw [norm_iteratedFDeriv_one]
    exact position_first c hw.2
  exact (term (le_refl j)).trans ((position_jets j).choose_spec.2 c w hw.2)

/-- The first step has empty remainder, independently of the higher symbol bound. -/
def C (L H : ℝ) : ℕ → ℝ
  | 0 => L
  | k+1 =>
    let B := remainder (k+1) H (C L H k)
    max (C L H k) (L * T L (A (k+1)) B + B)

theorem low_le (L H : ℝ) (j : ℕ) : L ≤ C L H j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [C]
    exact ih.trans (le_max_left ..)

theorem first_constant (hL : 1 ≤ L) (H : ℝ) : C L H 1 = L * (8/5 * (1+8*L)) := by
  change max L (L * T L 2 (remainder 1 H L) + remainder 1 H L) = _
  rw [remainder_one,add_zero]
  rw [max_eq_right (le_mul_of_one_le_right (zero_le_one.trans hL)
    (one_le_T hL (by norm_num) le_rfl))]
  unfold T
  ring

theorem variation_bound (h : Rays d s L ε X P) (hs : s ∈ d.J) (hw : w ∈ domain)
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hε : 0 ≤ ε) (hsmall : L*(1+4*L)*ε ≤ 1/8)
    (h₁ : Symbols d 1 L ε) (h₂ : Symbols d m H ε)
    (hj : 0 < j) (hm : j ≤ m) (hK : 1 ≤ K)
    (hlower : ∀ k, 0 < k → k < j → ∀ r ∈ Icc 0 s,
      ‖iteratedFDeriv ℝ k (state X P c r) w‖ ≤ K)
    {u : Fin j → W} (hu : ∀ i, ‖u i‖ ≤ 1) :
    (∀ t ∈ Icc 0 s, ‖iteratedFDeriv ℝ j (state X P c t) w u‖ ≤
      T L (A j) (remainder j H K)) ∧
    ‖iteratedFDeriv ℝ j (defect d c s) w u‖ ≤
      ε*s*(L*T L (A j) (remainder j H K) + remainder j H K) := by
  have hs' : s ∈ Icc (0:ℝ) 1 :=
    ⟨hs.1,(d.time_le hs).trans (div_le_self zero_le_one d.scale)⟩
  have hu' := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hu
  have hx : ‖variation X c w u s‖ ≤ 1 :=
    ((iteratedFDeriv ℝ j (path X c s) w).unit_le_opNorm hu').trans (terminal_position h hw hj)
  have hp : ‖variation P c w u 0‖ ≤ A j := by
    refine ((iteratedFDeriv ℝ j (path P c 0) w).unit_le_opNorm hu').trans ?_
    rw [initial_momentum h hw]
    exact chart_bound hw c j
  have hb := remainder_nonneg j (zero_le_one.trans hH) (zero_le_one.trans hK)
  have hh := increment hL (A_nonneg j) hb hε hsmall hs'
    (continuous_variation h.smoothX hw c u) (continuous_variation h.smoothP hw c u)
    hx hp fun _ ht => evolution h hs hw h₁ h₂ hj hm hK hlower hu ht
  rw [terminal_defect h hs hw]
  refine ⟨fun t ht => ?_,hh.2⟩
  rw [state_jet h ht hw]
  exact hh.1 t ht

theorem positive_orders (h : Rays d s L ε X P) (hs : s ∈ d.J) (hw : w ∈ domain)
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hε : 0 ≤ ε) (hsmall : L*(1+4*L)*ε ≤ 1/8)
    (h₁ : Symbols d 1 L ε) (h₂ : Symbols d m H ε) (c : Index) (hn : n ≤ m) :
    ∀ j, 0 < j → j ≤ n →
      (∀ t ∈ Icc 0 s, ‖iteratedFDeriv ℝ j (state X P c t) w‖ ≤ C L H n) ∧
      ‖iteratedFDeriv ℝ j (defect d c s) w‖ ≤ C L H n*ε*s := by
  have hL' := zero_le_one.trans hL
  have hs' := hs.1
  induction n with
  | zero => intro j hj hj'; omega
  | succ n ih =>
    intro j hj hj'
    have hK := hL.trans (low_le L H n)
    have hmono : C L H n ≤ C L H (n+1) := by rw [C]; exact le_max_left ..
    rcases Nat.eq_or_lt_of_le hj' with rfl|hlt
    · have hB := remainder_nonneg (n+1) (zero_le_one.trans hH) (zero_le_one.trans hK)
      let B := remainder (n+1) H (C L H n)
      let D := T L (A (n+1)) B
      have hD : 1 ≤ D := one_le_T hL (A_nonneg _) hB
      have hu : L*D+B ≤ C L H (n+1) := by rw [C]; exact le_max_right ..
      have hv : D ≤ C L H (n+1) :=
        (le_mul_of_one_le_left (zero_le_one.trans hD) hL).trans
          ((le_add_of_nonneg_right hB).trans hu)
      have hh := ih (Nat.le_of_succ_le hn)
      have hall (u : Fin (n+1) → W) (hunit : ∀ i, ‖u i‖ ≤ 1) :=
        variation_bound (c := c) h hs hw hL hH hε hsmall h₁ h₂ hj hn hK
          (fun k hk hkn => (hh k hk (Nat.le_of_lt_succ hkn)).1) hunit
      have hp := hL'.trans (low_le L H (n+1))
      constructor
      · intro t ht
        exact opNorm_le hp fun u hu => ((hall u hu).1 t ht).trans hv
      · refine opNorm_le (by positivity) fun u hunit => ((hall u hunit).2).trans ?_
        exact (mul_le_mul_of_nonneg_left hu (mul_nonneg hε hs')).trans_eq (by ring)
    · obtain ⟨hz,hq⟩ := ih (Nat.le_of_succ_le hn) j hj (Nat.le_of_lt_succ hlt)
      exact ⟨fun t ht => (hz t ht).trans hmono,hq.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono hε) hs')⟩

end Curvature.Exterior.Momentum
