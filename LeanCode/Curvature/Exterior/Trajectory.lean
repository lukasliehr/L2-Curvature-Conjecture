import Curvature.Exterior.Trajectory.Increment

/-!
# Near-identity bounds for spatial trajectories

Lemma 70.18 (`st:fd094-1:trajectory`). The order-d velocity norm
already contains all lower orders, so a single number L = L_d
suffices. The same constant works for both caps and for b = 0.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Trajectory

open Harmonic (X)
open Optical.JetProducts (jet)
open Initial.Annulus (cNorm)
open Weighted (JetIndex)

variable {s b t L : ℝ} {Z W : Field} {m : ℕ}

def cost (m : ℕ) (L : ℝ) :=
  1 + (Fintype.card (JetIndex m):ℝ) * jetCost (3^m * L) m

theorem cost_pos (m : ℕ) (hL : 0 ≤ L) : 0 < cost m L :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (Nat.cast_nonneg _) (jetCost_nonneg _ (by positivity)))

theorem Flow.estimate (h : Flow s W Z) (hL : 0 ≤ L) (hb : b ∈ Icc (0:ℝ) 2)
    (hW : ∀ t ∈ Icc 0 s, cNorm outer m (slice W t) ≤ ENNReal.ofReal (L*b))
    (ht : t ∈ Icc 0 s) :
    cNorm inner m (slice Z t - id) ≤ ENNReal.ofReal (cost m L * b * t) := by
  have hc : ∀ r ∈ Icc 0 s, ∀ z ∈ outer, jet m (slice W r) z ≤ (3^m * L) * b := by
    intro r hr z hz
    rw [mul_assoc]
    exact jet_of_cNorm ((Momentum.smooth_parameter h.field hr).contDiffAt
      (isOpen_ball.mem_nhds hz)) hz (mul_nonneg hL hb.1) (hW r hr)
  refine (cNorm_of_jet isOpen_ball ((h.path_smooth ht).sub contDiffOn_id)
    (fun _ hy => h.displacement (by positivity) hb hc hy ht)).trans
      (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hb.1) ht.1

theorem estimate (m : ℕ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s b : ℝ} {W Z : Field}, Flow s W Z → b ∈ Icc (0:ℝ) 2 →
      (∀ r ∈ Icc 0 s, cNorm outer m (slice W r) ≤ ENNReal.ofReal (L*b)) →
      ∀ t ∈ Icc 0 s, cNorm inner m (slice Z t - id) ≤ ENNReal.ofReal (C * b * t) :=
  ⟨cost m L,cost_pos m hL,fun {_ _ _ _} h hb hW _ ht => h.estimate hL hb hW ht⟩

/-- Version with only continuous extensions of the interior derivatives.
The differential equation is needed only for interior times. -/
theorem trajectory (L : ℕ → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ∀ m : ℕ, ∃ C : ℝ, C = cost m (L m) ∧ 0 < C ∧
      ∀ {s b : ℝ} {W Z : Field}, s ∈ Ioc (0:ℝ) 2 → b ∈ Icc (0:ℝ) 2 →
      Extends s outer W → Extends s inner Z →
      (∀ r ∈ Icc 0 s, MapsTo (slice Z r) inner outer) →
      (∀ y ∈ inner, Z (0,y) = y) →
      (∀ r ∈ Ioo 0 s, ∀ y ∈ inner, HasDerivAt (fun v => Z (v,y)) (W (r,Z (r,y))) r) →
      (∀ i : ℕ, ∀ r ∈ Icc 0 s, cNorm outer i (slice W r) ≤ ENNReal.ofReal (L i*b)) →
      ∀ t ∈ Icc 0 s, cNorm inner m (slice Z t - id) ≤ ENNReal.ofReal (C * b * t) := by
  refine fun m => ⟨_,rfl,cost_pos m (hL m),?_⟩
  intro s b W Z hs hb hW hZ hm h₀ he h t ht
  have hf : Flow s W Z :=
    ⟨hs,hW.closed hs.1 isOpen_ball,hZ.closed hs.1 isOpen_ball,hm,h₀,he⟩
  exact hf.estimate (hL m) hb (h m) ht

end Curvature.Exterior.Trajectory
