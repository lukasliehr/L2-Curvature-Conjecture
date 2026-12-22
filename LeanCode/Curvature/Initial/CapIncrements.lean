import Curvature.Initial.CapIncrements.Polynomial

/-!
# Angular derivatives on either cap

Lemma `st:fg084-1:cap-increments`. Both sides of the ordered pair
use the same constant. The sum estimate holds for every ordered
choice of at most two coordinate derivatives. The polynomial is
evaluated on the open set of positive separation, where
`evaluate_eq` identifies it with the actual coefficient row on
the closed cap.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.CapIncrements
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart frame)
open Coercivity (velocity size smallDisk)
open DiagonalCaps (Geometry Caps)
open StructuredSymbol (Pair)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

def Y (P : Pair) (x : Space) {ν : Sphere} (b : Frame ν) (z : Plane) :=
  P.caps.scale⁻¹ • (P.G.N (omega P.caps b z) x - P.G.N ν x)

structure Joint (R K : ℝ) (Y : Plane → Space) (Q : Plane → ℂ) : Prop where
  normal : Bound R K Y
  coefficient : Bound R K Q
  value : ∀ z ∈ closedBall (0:Plane) R, ‖Y z‖ + ‖Q z‖ ≤ K
  first : ∀ z ∈ closedBall (0:Plane) R, ∀ i : Fin 2,
    ‖velocity Y (axis i) z‖ + ‖velocity Q (axis i) z‖ ≤ K
  second : ∀ z ∈ closedBall (0:Plane) R, ∀ i j : Fin 2,
    ‖velocity (velocity Y (axis j)) (axis i) z‖ +
      ‖velocity (velocity Q (axis j)) (axis i) z‖ ≤ K

theorem joint {R K M J : ℝ} {Y : Plane → Space} {Q : Plane → ℂ}
    (hy : Bound R M Y) (hq : Bound R J Q) (hm : M ≤ K) (hj : J ≤ K) (hk : 0 ≤ K) :
    Joint R (2*K) Y Q := by
  have ha : M ≤ 2*K := by linarith
  have hb : M + J ≤ 2*K := by linarith
  exact ⟨⟨hy.smooth,fun z hz => (hy.value z hz).trans ha,
    fun z hz i => (hy.first z hz i).trans ha,
    fun z hz i j => (hy.second z hz i j).trans ha⟩,
    hq.mono (by linarith),
    fun z hz => (add_le_add (hy.value z hz) (hq.value z hz)).trans hb,
    fun z hz i => (add_le_add (hy.first z hz i) (hq.first z hz i)).trans hb,
    fun z hz i j => (add_le_add (hy.second z hz i j) (hq.second z hz i j)).trans hb⟩

theorem increments {Q : Rows.Value} (hq : Rows.Polynomial Q) (c C₁ c₀ c₁ c₂ : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ P : Pair, P.caps.c = c → P.C₁ = C₁ → P.c₀ = c₀ →
      P.c₁ = c₁ → P.c₂ = c₂ → CapTests.NormalHessian P.G P.C₁ →
      ∀ (x : Space) {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂),
        (∀ (b : Frame P.pair.left.center), ∀ z ∈ P.pair.right.cap,
          Joint P.caps.c K (Y P x b)
            (fun t => evaluate Q P x h₁ h₂ (omega P.caps b t) z)) ∧
        ∀ (b : Frame P.pair.right.center), ∀ w ∈ P.pair.left.cap,
          Joint P.caps.c K (Y P x b)
            (fun t => evaluate Q P x h₁ h₂ w (omega P.caps b t)) := by
  obtain ⟨J,hJ⟩ := polynomial hq C₁ c₀ c₁ c₂
  let K := max 1 (max (incrementCost C₁ c) J)
  have hk : 1 ≤ K := le_max_left ..
  have hj : J ≤ K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨2*K,by linarith,?_⟩
  intro P hc hN ha hb hd h x l₁ l₂ h₁ h₂
  have hm : incrementCost P.C₁ P.caps.c ≤ K := by
    rw [hN,hc]
    exact (le_max_left ..).trans (le_max_right ..)
  constructor
  · intro b z hz
    exact joint (increment_bound P h x b)
      (hJ P hN ha hb hd x (Curve.onLeft P h x b hz) h₁ h₂) hm hj (zero_le_one.trans hk)
  intro b w hw
  exact joint (increment_bound P h x b)
    (hJ P hN ha hb hd x (Curve.onRight P h x b hw) h₁ h₂) hm hj (zero_le_one.trans hk)

end Curvature.Initial.CapIncrements
