import Curvature.WaveAtlas.Cut.Initial

/-!
# Choosing fill bounds before the data

Use finite running sums of the derivative constants of all
geometric cutoffs. The order-j bound consults higher estimates
only for indices between three and j. The weights and the first
three derivative bounds use no high-order data.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas.Cutoffs

open Harmonic (X)
open CutoffEstimates (cost cost_finite)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R : ℝ} {N : ℕ} {L : Layout Y r R N}
    (C : Cutoffs L) (M : ℝ) (B : ℕ → ℝ)

def derivativeCost (j : ℕ) := ∑ m ∈ Finset.range (j+1), ∑ i, cost (C.χ i) m

def running (j : ℕ) :=
  ∑ m ∈ Finset.range (j+1), ENNReal.ofReal (capValue M B m)

def fillSize := (C.derivativeCost 2 * ENNReal.ofReal ((R+4)*M)).toReal

def fillOrder (j : ℕ) :=
  (C.derivativeCost j * (ENNReal.ofReal ((R+4)*M) + running M B j)).toReal

theorem derivativeCost_finite (j : ℕ) : C.derivativeCost j < ⊤ :=
  ENNReal.sum_lt_top.mpr fun m _ => ENNReal.sum_lt_top.mpr fun i _ =>
    cost_finite (C.smooth i) (C.range i) (C.constant i) m

theorem derivativeCost_ge (i : L.Patches) (j : ℕ) : cost (C.χ i) j ≤ C.derivativeCost j :=
  (Finset.single_le_sum (f := fun i => cost (C.χ i) j) (fun _ _ => zero_le)
    (Finset.mem_univ _)).trans (Finset.single_le_sum
      (f := fun m => ∑ i, cost (C.χ i) m) (fun _ _ => zero_le) (Finset.self_mem_range_succ j))

theorem derivativeCost_mono : Monotone C.derivativeCost := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

theorem running_finite (j : ℕ) : running M B j < ⊤ :=
  ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

theorem running_ge (j : ℕ) : ENNReal.ofReal (capValue M B j) ≤ running M B j :=
  Finset.single_le_sum (f := fun m => ENNReal.ofReal (capValue M B m))
    (fun _ _ => zero_le) (Finset.self_mem_range_succ j)

theorem running_mono : Monotone (running M B) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

theorem order_finite (j : ℕ) :
    C.derivativeCost j * (ENNReal.ofReal ((R+4)*M) + running M B j) < ⊤ :=
  ENNReal.mul_lt_top (C.derivativeCost_finite _)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,running_finite M B j⟩)

theorem ofReal_fillSize :
    ENNReal.ofReal (C.fillSize M) = C.derivativeCost 2 * ENNReal.ofReal ((R+4)*M) :=
  ENNReal.ofReal_toReal (ENNReal.mul_lt_top (C.derivativeCost_finite 2) ENNReal.ofReal_lt_top).ne

theorem ofReal_fillOrder (j : ℕ) :
    ENNReal.ofReal (C.fillOrder M B j) =
      C.derivativeCost j * (ENNReal.ofReal ((R+4)*M) + running M B j) :=
  ENNReal.ofReal_toReal (C.order_finite M B j).ne

theorem fillSize_nonneg : 0 ≤ C.fillSize M := ENNReal.toReal_nonneg

theorem fillOrder_nonneg (j : ℕ) : 0 ≤ C.fillOrder M B j := ENNReal.toReal_nonneg

theorem fillOrder_mono : Monotone (C.fillOrder M B) := fun _ j h =>
  ENNReal.toReal_mono (C.order_finite M B j).ne (mul_le_mul' (C.derivativeCost_mono h)
    (add_le_add le_rfl (running_mono M B h)))

theorem fillOrder_congr {B' : ℕ → ℝ} (j : ℕ) (h : ∀ l, 3 ≤ l → l ≤ j → B l = B' l) :
    C.fillOrder M B j = C.fillOrder M B' j := by
  have he : running M B j = running M B' j := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    by_cases h₀ : l ≤ 2
    · rw [capValue_low M B h₀,capValue_low M B' h₀]
    · simp [capValue,h₀,h l (by omega) (by omega)]
  rw [fillOrder,he]
  rfl

theorem fillOrder_low {j : ℕ} (hj : j ≤ 2) : C.fillOrder M B j = C.fillOrder M 0 j :=
  C.fillOrder_congr M B j (fun _ _ _ => by omega)

end Curvature.WaveAtlas.Cutoffs
