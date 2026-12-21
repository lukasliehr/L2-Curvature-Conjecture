import Curvature.Harmonic.Exterior.Orders.Uniform
import Curvature.Harmonic.Exterior.Low

/-!
# Unweighted orders in a fixed harmonic chart

Proposition `st:a3-harmonic-order:coordinates`. The two low weighted
norms are evaluated at the midpoint. The exterior radius is independent
of the intrinsic size; the annular constant is chosen from the purely
Euclidean estimates before the datum. The same chart works at all
orders when all intrinsic sizes are finite.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Weighted (MemWeighted MemSobolev exterior weightedNorm)
open Extension.Ball.Density (D₁)
open LimitNotation (cSize)

namespace Orders

variable (D : MaximalData) {r Λ R s : ℝ} (c : ExteriorChart D.metric r Λ) {q : ℕ}

def lowSize (R : ℝ) : ℝ :=
  (weightedNorm (exterior ((R+r)/2)) 2 (-1/2) (c.G-1) +
    weightedNorm (exterior ((R+r)/2)) 1 (-3/2) (c.J D.k)).toReal

def WeightedAt (s : ℝ) : Prop :=
  MemWeighted (exterior s) 2 (-1/2) (c.G-1) ∧ MemWeighted (exterior s) 1 (-3/2) (c.J D.k)

theorem lowSize_eq (hw : WeightedAt D c ((R+r)/2)) :
    ENNReal.ofReal (lowSize D c R) =
      weightedNorm (exterior ((R+r)/2)) 2 (-1/2) (c.G-1) +
        weightedNorm (exterior ((R+r)/2)) 1 (-3/2) (c.J D.k) :=
  ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hw.1.2.ne,hw.2.2.ne⟩)

theorem smooth_on (hs : r ≤ s) :
    ContDiffOn ℝ ∞ c.G (exterior s) ∧ ContDiffOn ℝ ∞ (c.J D.k) (exterior s) := by
  have he : (exterior s : Set X) ⊆ c.y.target := fun _ hx => c.mem_target.mpr (hs.trans_lt hx)
  exact ⟨c.smooth.mono he,(second_smooth c (second_regular D c)).mono he⟩

theorem low (hR : r < R) (hw : WeightedAt D c ((R+r)/2)) (hq : q ≤ 1) :
    MemSobolev (exterior R) q (D₁ c.G) ∧ MemSobolev (exterior R) q (c.J D.k) ∧
      hnorm (exterior R) q (D₁ c.G) + hnorm (exterior R) q (c.J D.k) ≤
        ENNReal.ofReal (Real.sqrt 2 * lowSize D c R) := by
  obtain ⟨hG,hJ⟩ := smooth_on D c (by linarith : r ≤ (R+r)/2)
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),lowSize_eq D c hw]
  exact weighted_low_restrict hG hJ hw.1 hw.2
    (fun _ hx => (show (R+r)/2 ≤ R by linarith).trans_lt hx) hq

theorem input (hR : r < R) (hw : WeightedAt D c ((R+r)/2)) (hP : D.P (q-1) < ⊤) :
    Input c.G (c.J D.k) q R r Λ (lowSize D c R) (D.P (q-1)).toReal := by
  have hM : 0 ≤ lowSize D c R := ENNReal.toReal_nonneg
  obtain ⟨hG,hJ⟩ := smooth_on D c (le_refl r)
  refine ⟨hG,hJ,?_,c.inverse_tail hR hw.1 ?_ hM,system D c hP⟩
  · obtain ⟨hG',hJ'⟩ := smooth_on D c hR.le
    exact initial_control (firstRadius_ge c.radius hR c.one hM) hG' hJ'
      (low D c hR hw le_rfl).2.2
  · rw [lowSize_eq D c hw]
    exact le_self_add

theorem high (hR : r < R) (hw : WeightedAt D c ((R+r)/2))
    (hq : 2 ≤ q) (hP : D.P (q-1) < ⊤) :
    let M := lowSize D c R
    let p := (D.P (q-1)).toReal
    MemSobolev (exterior R) q (D₁ c.G) ∧ MemSobolev (exterior R) q (c.J D.k) ∧
      hnorm (exterior R) q (D₁ c.G) + hnorm (exterior R) q (c.J D.k) ≤
        ENNReal.ofReal (B q R r Λ M p) * annularSize c.G (c.J D.k) q R (T q R r Λ M) :=
  B_uniform hq c.radius hR c.one ENNReal.toReal_nonneg _ _ (input D c hR hw hP)

theorem annular_finite (hR : r < R) (t : ℝ) (q : ℕ) :
    annularSize c.G (c.J D.k) q R t < ⊤ := by
  have hs : annulus R t ⊆ exterior r := fun _ hx => hR.trans_le hx.1
  obtain ⟨hG,hJ⟩ := smooth_on D c (le_refl r)
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top,annulus_cSize hG hs _⟩,annulus_cSize hJ hs _⟩

end Orders

open Orders (WeightedAt lowSize B T)

variable (D : MaximalData) {r Λ R : ℝ} (c : ExteriorChart D.metric r Λ)
    (hw : ∀ s > r, WeightedAt D c s) (hR : r < R)

include hw hR

/-- Only the intrinsic order q-1 is needed at the requested high order.
The chart source is open, so the argument also applies without a condition
on the compact set removed to obtain that source. -/
theorem coordinates (q : ℕ) (hP : 2 ≤ q → D.P (q-1) < ⊤) :
    let M := lowSize D c R
    let p := (D.P (q-1)).toReal
    let A := annulus R (T q R r Λ M)
    let N := hnorm (exterior R) q (D₁ c.G) + hnorm (exterior R) q (c.J D.k)
    MemSobolev (exterior R) q (D₁ c.G) ∧ MemSobolev (exterior R) q (c.J D.k) ∧
      N < ⊤ ∧ (q ≤ 1 → N ≤ ENNReal.ofReal (Real.sqrt 2 * M)) ∧
      (2 ≤ q → R ≤ T q R r Λ M ∧
        N ≤ ENNReal.ofReal (B q R r Λ M p) * (1 + cSize A (q+1) c.G + cSize A q (c.J D.k))) := by
  intro M p A N
  have hh := hw ((R+r)/2) (by linarith)
  rcases le_or_gt q 1 with hq|hq
  · obtain ⟨h₁,h₂,h₃⟩ := Orders.low D c hR hh hq
    exact ⟨h₁,h₂,h₃.trans_lt ENNReal.ofReal_lt_top,fun _ => h₃,fun h => by omega⟩
  · obtain ⟨h₁,h₂,h₃⟩ := Orders.high D c hR hh hq (hP hq)
    have ht := Orders.T_le q c.radius hR c.one (show 0 ≤ M from ENNReal.toReal_nonneg)
    exact ⟨h₁,h₂,h₃.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (Orders.annular_finite D c hR _ _)),fun h => by omega,fun _ => ⟨ht,h₃⟩⟩

theorem all_orders (hP : ∀ m, D.P m < ⊤) (q : ℕ) :
    MemSobolev (exterior R) q (D₁ c.G) ∧ MemSobolev (exterior R) q (c.J D.k) ∧
      hnorm (exterior R) q (D₁ c.G) + hnorm (exterior R) q (c.J D.k) < ⊤ := by
  obtain ⟨h₁,h₂,h₃,_⟩ := coordinates D c hw hR q (fun _ => hP _)
  exact ⟨h₁,h₂,h₃⟩

end Curvature.Harmonic.ExteriorChart
