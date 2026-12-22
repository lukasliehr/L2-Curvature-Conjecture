import Curvature.Initial.CompactPair.Euclidean

/-!
# Locality of the two ordered divergences

Agreement on an open set suffices for both derivatives. This is
also applied where the cutoff itself may vary. There its two
contributions cancel before integration.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CompactPair
open Angular (Sphere Space)
open Parabolic.Graph (Ambient Field)
open DiagonalCaps (Geometry Caps Side pairing)
open Inversion (Seed Amplitude flat)
open Differentiate (unit normalization)
open StructuredSymbol (Pair Symbol S1)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)

open Double (multiple)

def first (G : Geometry) (w z : Sphere) (x : Ambient) :=
  (G.a z x / G.h w z x) • (G.N z x - G.s w z x • G.N w x)

def second (G : Geometry) (w z : Sphere) (x : Ambient) :=
  (G.a w x / G.h w z x) • (G.N w x - G.s w z x • G.N z x)

def action (G : Geometry) (w z : Sphere) (V : Ambient → ℂ) :=
  G.metric.complexDiv (multiple (G.metric.complexDiv (multiple V (first G w z))) (second G w z))

theorem action_eq (w z : Sphere) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (G : Geometry) (V : Ambient → ℂ) :
    (G.pair w z r s hr hs).adjoint₂ ((G.pair w z r s hr hs).adjoint₁ V) = action G w z V :=
  rfl

theorem adjoint_eq (w z : Sphere) :
    (fun x => adjoint P x w z) = action P.G w z (fun y => amplitude P y w z) := rfl

variable {G H : Geometry} {s : Set Ambient} {F V : Ambient → ℂ} {X Y : Ambient → Ambient}

private theorem div_congr (ho : IsOpen s)
    (hc : ∀ x ∈ s, ∀ u v, G.metric.Γ x u v = H.metric.Γ x u v)
    (he : EqOn X Y s) : EqOn (G.metric.div X) (H.metric.div Y) s := by
  intro x hx
  have hd := (he.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
  rw [Double.Metric.div,Double.Metric.div]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Double.Metric.nabla_apply,Double.Metric.nabla_apply,hd,he hx,hc x hx]

private theorem multiple_congr (ho : IsOpen s)
    (hc : ∀ x ∈ s, ∀ u v, G.metric.Γ x u v = H.metric.Γ x u v)
    (he : EqOn X Y s) (hv : EqOn F V s) :
    EqOn (G.metric.complexDiv (multiple F X)) (H.metric.complexDiv (multiple V Y)) s := by
  have hh (L : ℂ → ℝ) : EqOn (fun x => L (F x) • X x) (fun x => L (V x) • Y x) s :=
    fun x hx => by dsimp only; rw [he hx,hv hx]
  exact fun _ hx => Complex.ext (div_congr ho hc (hh Complex.re) hx)
    (div_congr ho hc (hh Complex.im) hx)

theorem action_congr (w z : Sphere) (ho : IsOpen s)
    (hc : ∀ x ∈ s, ∀ u v, G.metric.Γ x u v = H.metric.Γ x u v)
    (h₁ : EqOn (first G w z) (first H w z) s)
    (h₂ : EqOn (second G w z) (second H w z) s) (hv : EqOn F V s) :
    EqOn (action G w z F) (action H w z V) s :=
  multiple_congr ho hc h₂ (multiple_congr ho hc h₁ hv)

theorem action_local (G : Geometry) (w z : Sphere) {x : Ambient}
    (hv : F =ᶠ[𝓝 x] V) : action G w z F x = action G w z V x := by
  obtain ⟨O,hO,ho,hx⟩ := _root_.mem_nhds_iff.mp hv
  exact action_congr w z ho (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (show EqOn F V O from fun _ hy => hO hy) hx

theorem flat_zero_action (w z : Sphere) (c : ℂ) (x : Ambient) :
    action euclidean w z (fun _ => c) x = 0 := by
  have hh (y : Ambient) :
      first euclidean w z y =
        (1 / (1 - euclidean.s w z 0^2)) • (z.val - euclidean.s w z 0 • w.val) := by
    simp only [first,Geometry.h,flat_s,flat_N,flat_a]
  have hz : euclidean.metric.complexDiv (multiple (fun _ => c) (first euclidean w z)) =
      fun _ => 0 := by
    funext y
    rw [funext hh]
    apply Complex.ext <;>
      simp [Double.Metric.complexDiv,multiple,Double.Metric.div,Double.Metric.nabla_apply,
        flat_connection]
  rw [action,hz]
  apply Complex.ext <;>
    simp [Double.Metric.complexDiv,multiple,Double.Metric.div,Double.Metric.nabla_apply,
      flat_connection]

theorem exterior_action (w z : Sphere) (W : Ambient → ℂ) :
    EqOn (action P.G w z (fun y => W y * amplitude P y w z))
      (action euclidean w z (fun y => W y * background P w z))
        {x | P.G.R₀ < ‖x‖} := by
  refine action_congr w z (isOpen_lt continuous_const continuous_norm)
    (fun x hx u v => (P.G.Γ_exterior (le_of_lt hx) u v).trans (flat_connection x u v).symm)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · simp only [first,Geometry.h,P.G.N_exterior _ (le_of_lt hx),P.G.a_exterior _ (le_of_lt hx),
      flat_a,flat_N,coincident_s P (le_of_lt hx)]
  · simp only [second,Geometry.h,P.G.N_exterior _ (le_of_lt hx),P.G.a_exterior _ (le_of_lt hx),
      flat_a,flat_N,coincident_s P (le_of_lt hx)]
  · simp only [amplitude,background,P.b.eq_background _ _ (le_of_lt hx),
      P.c.eq_background _ _ (le_of_lt hx)]

theorem adjoint_zero (w z : Sphere) {x : Ambient} (hx : P.G.R₀ < ‖x‖) :
    adjoint P x w z = 0 := by
  have hh := exterior_action P w z (fun _ => 1) (show x ∈ {y | P.G.R₀ < ‖y‖} from hx)
  simp only [one_mul] at hh
  exact hh.trans (flat_zero_action w z _ x)

end Curvature.Initial.CompactPair
