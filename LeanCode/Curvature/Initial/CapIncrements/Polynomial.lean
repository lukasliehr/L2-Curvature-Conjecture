import Curvature.Initial.CapIncrements.Curve

/-!
# Uniform estimates for direction polynomials

Choose constants by induction over the polynomial before choosing
the phase, directions, frequencies, frame or spatial point.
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

def variableCost (C₁ c₀ c₁ c₂ : ℝ) : Rows.Variable → ℝ
  | .d => 2
  | .s => sCost C₁
  | .S => SCost C₁ c₀ c₂
  | .H => HCost C₁ c₀ c₂
  | .invH => invCost (HCost C₁ c₀ c₂) c₁
  | .normal _ _ => normalCost C₁
  | .R _ => differenceCost C₁ c₀ c₂
  | .U _ _ => UCost C₁ c₀ c₂
  | .metric _ _ => 2
  | .inverse _ _ => 2

namespace Curve
variable {P : Pair} {x : Space} (A : Curve P x)
    {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂)

def apply (Q : Rows.Value) (t : Plane) := evaluate Q P x h₁ h₂ (A.w t) (A.z t)

theorem extend {K : ℝ} {Q : Rows.Value} {f : Plane → ℂ}
    (hf : Bound P.caps.c K f) (he : ∀ t (hx : x ∈ (A.D h₁ h₂ t).U),
      Q ⟨Rows.onCaps P (A.w t) (A.z t) h₁ h₂,x,hx⟩ = f t) :
    Bound P.caps.c K (A.apply h₁ h₂ Q) := by
  refine hf.congr fun t ht => ?_
  filter_upwards [A.positive ht] with u hu
  rw [apply,evaluate,dif_pos hu]
  exact he _ _

theorem variable_bound (v : Rows.Variable) :
    Bound P.caps.c (variableCost P.C₁ P.c₀ P.c₁ P.c₂ v)
      (A.apply h₁ h₂ (fun p => (v.eval p : ℂ))) := by
  cases v with
  | d =>
    have hd : ‖P.d‖ ≤ 2 := by rw [Real.norm_of_nonneg P.d_pos.le]; exact P.d_le
    exact A.extend h₁ h₂ (Bound.const hd).ofReal (fun _ _ => rfl)
  | s => exact A.extend h₁ h₂ A.s_bound.ofReal (fun _ _ => rfl)
  | S => exact A.extend h₁ h₂ (A.S_bound h₁ h₂).ofReal (fun _ _ => rfl)
  | H => exact A.extend h₁ h₂ (A.H_bound h₁ h₂).ofReal (fun _ _ => rfl)
  | invH => exact A.extend h₁ h₂ (A.invH_bound h₁ h₂).ofReal (fun _ _ => rfl)
  | normal side i =>
    cases side
    · exact A.extend h₁ h₂ (A.left.component i).ofReal (fun _ _ => rfl)
    exact A.extend h₁ h₂ (A.right.component i).ofReal (fun _ _ => rfl)
  | R i => exact A.extend h₁ h₂ (A.divided.component i).ofReal (fun _ _ => rfl)
  | U side i =>
    cases side
    · exact A.extend h₁ h₂ (A.U₁_bound h₁ h₂ i).ofReal (fun _ _ => rfl)
    exact A.extend h₁ h₂ (A.U₂_bound h₁ h₂ i).ofReal (fun _ _ => rfl)
  | metric i j =>
    exact A.extend h₁ h₂ (Bound.const (metric_entry P.G x i j)).ofReal (fun _ _ => rfl)
  | inverse i j =>
    exact A.extend h₁ h₂ (Bound.const (inverse_entry P.G x i j)).ofReal (fun _ _ => rfl)

theorem apply_add (U V : Rows.Value) :
    A.apply h₁ h₂ (fun p => U p + V p) =
      fun t => A.apply h₁ h₂ U t + A.apply h₁ h₂ V t := by
  funext t
  by_cases hh : 0 < P.G.h (A.w t) (A.z t) x <;> simp [apply,evaluate,hh]

theorem apply_mul (U V : Rows.Value) :
    A.apply h₁ h₂ (fun p => U p * V p) =
      fun t => A.apply h₁ h₂ U t * A.apply h₁ h₂ V t := by
  funext t
  by_cases hh : 0 < P.G.h (A.w t) (A.z t) x <;> simp [apply,evaluate,hh]

end Curve

theorem polynomial {Q : Rows.Value} (hq : Rows.Polynomial Q) (C₁ c₀ c₁ c₂ : ℝ) :
    ∃ K : ℝ, ∀ P : Pair, P.C₁ = C₁ → P.c₀ = c₀ → P.c₁ = c₁ → P.c₂ = c₂ →
      ∀ (x : Space) (A : Curve P x) {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂),
        Bound P.caps.c K (A.apply h₁ h₂ Q) := by
  induction hq with
  | gen v =>
    refine ⟨variableCost C₁ c₀ c₁ c₂ v,?_⟩
    intro P hN ha hb hc x A l₁ l₂ h₁ h₂
    simpa only [hN,ha,hb,hc] using A.variable_bound h₁ h₂ v
  | coeff f _ hf =>
    obtain ⟨K,hK⟩ := hf
    exact ⟨K,fun _ _ _ _ _ x A _ _ h₁ h₂ =>
      A.extend h₁ h₂ (Bound.const (hK x)) (fun _ _ => rfl)⟩
  | add _ _ hU hV =>
    obtain ⟨J,hJ⟩ := hU
    obtain ⟨K,hK⟩ := hV
    refine ⟨J+K,?_⟩
    intro P hN ha hb hc x A l₁ l₂ h₁ h₂
    rw [Curve.apply_add]
    exact (hJ P hN ha hb hc x A h₁ h₂).add (hK P hN ha hb hc x A h₁ h₂)
  | mul _ _ hU hV =>
    obtain ⟨J,hJ⟩ := hU
    obtain ⟨K,hK⟩ := hV
    refine ⟨4*J*K,?_⟩
    intro P hN ha hb hc x A l₁ l₂ h₁ h₂
    rw [Curve.apply_mul]
    exact (hJ P hN ha hb hc x A h₁ h₂).mul (hK P hN ha hb hc x A h₁ h₂)

end Curvature.Initial.CapIncrements
