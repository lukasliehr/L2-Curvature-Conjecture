import Curvature.Optical.FixedFace.Bridge
import Curvature.Optical.FixedFace.Projections.Norm

/-!
# The projection bound for the normal and screen slots

Lemma `st:fd109-1:projection-derivatives`. The slice part `∇^E` of the spacetime connection is
metric and V is a unit field, so the bound of `Projection.Norm` applies along every map into the
closed slab. The identity map gives all spacetime directions, a slice or section map gives the
tangent directions of one cut, and the face map gives the directions of the cylinder. The
projections of the spacetime connection are the ones of the cylinder.
-/

open Filter Function Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Projection

open AngularGeometry (LocalMetric)
open Bel (ChartPoint ChartSpace)
open Chart (Form)

variable {S : ℝ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {r : ℕ}

theorem entry_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {h : F → Form E} {D : Set F} {x : F} (hD : UniqueDiffWithinAt ℝ D x)
    (hd : DifferentiableWithinAt ℝ h D x) (X : F) (v w : E) :
    fderivWithin ℝ (fun y => h y v w) D x X = fderivWithin ℝ h D x X v w := by
  rw [((hd.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const v x D)).clm_apply
    (hasFDerivWithinAt_const w x D)).fderivWithin hD]
  simp

section Framed

variable (B : Lapse.Framed S) (φ : N → ChartPoint) (D : Set N)

/-- The connection `∇^E` on slice vectors along a map into the slab. -/
def slice : Coefficients N ChartSpace := fun x =>
  (((ContinuousLinearMap.compL ℝ ChartSpace ChartPoint ChartSpace (.snd ℝ ℝ ChartSpace)).comp
    ((ContinuousLinearMap.compL ℝ ChartSpace ChartPoint ChartPoint).flip
      (.inr ℝ ℝ ChartSpace))).comp (B.Γ (φ x))).comp (fderivWithin ℝ φ D x)

theorem slice_apply (x X : N) (v : ChartSpace) :
    slice B φ D x X v = (B.Γ (φ x) (fderivWithin ℝ φ D x X) (0,v)).2 := rfl

variable {B φ D} {x : N} {z : ChartPoint}

theorem slab_deriv (hS : 0 < S) (hz : z ∈ Lapse.slab S) (X : ChartPoint) :
    fderivWithin ℝ (id : ChartPoint → ChartPoint) (Lapse.slab S) z X = X := by
  rw [fderivWithin_id (ClosedData.unique hS z hz)]
  rfl

theorem slice_metric (z : ChartPoint) (ξ : ChartPoint) (w : ChartSpace) :
    B.metric z ξ (0,w) = B.g z ξ.2 w := by simp [Lapse.Fields.metric_apply]

theorem metric_diff (hz : z ∈ Lapse.slab S) :
    DifferentiableWithinAt ℝ B.g (Lapse.slab S) z :=
  (Lapse.Framed.regular B.smooth_g z hz).differentiableWithinAt (by simp)

/-- The slice part of the connection is compatible with the slice metric. -/
theorem slice_compatible (hz : z ∈ Lapse.slab S) (ξ : ChartPoint) (v w : ChartSpace) :
    fderivWithin ℝ B.g (Lapse.slab S) z ξ v w =
      B.g z (B.Γ z ξ (0,v)).2 w + B.g z v (B.Γ z ξ (0,w)).2 := by
  have h : fderivWithin ℝ B.metric (Lapse.slab S) z ξ (0,v) (0,w) =
      B.metric z (B.Γ z ξ (0,v)) (0,w) + B.metric z (0,v) (B.Γ z ξ (0,w)) :=
    LocalMetric.compatible_const (P := B.localMetric) (B.mem_R hz) ξ (0,v) (0,w)
  rw [B.metric_symm hz (0,v),slice_metric,slice_metric,B.symmetric z hz _ v,
    ← entry_deriv (B.unique z hz) ((B.metric_smooth z hz).differentiableWithinAt (by simp))] at h
  rw [← h,← entry_deriv (B.unique z hz) (metric_diff hz)]
  simp only [slice_metric]

/-- A smooth unit slice field gives the splitting of the slice vectors along each map. -/
theorem normal_along {V : ChartPoint → ChartSpace}
    (hV : ∀ z ∈ Lapse.slab S, DifferentiableWithinAt ℝ V (Lapse.slab S) z)
    (hu : ∀ z ∈ Lapse.slab S, B.g z (V z) (V z) = 1) (hφ : MapsTo φ D (Lapse.slab S))
    (hd : DifferentiableWithinAt ℝ φ D x) (hD : UniqueDiffWithinAt ℝ D x) (hx : x ∈ D) :
    Normal (slice B φ D) (fun y => B.g (φ y)) (fun y => V (φ y)) D x where
  mem := hx
  unique := hD
  metric := (metric_diff (hφ hx)).comp x hd hφ
  field := (hV _ (hφ hx)).comp x hd hφ
  symm y hy := B.symmetric _ (hφ hy)
  unit y hy := hu _ (hφ hy)
  compatible X v w := by
    change fderivWithin ℝ (B.g ∘ φ) D x X v w = _
    rw [((metric_diff (hφ hx)).hasFDerivWithinAt.comp x hd.hasFDerivWithinAt hφ).fderivWithin hD]
    exact slice_compatible (hφ hx) _ v w

/-- The derivative along a map of a slice field of the slab. -/
theorem vec_along {Y : ChartPoint → ChartSpace}
    (hY : DifferentiableWithinAt ℝ Y (Lapse.slab S) (φ x)) (hφ : MapsTo φ D (Lapse.slab S))
    (hd : DifferentiableWithinAt ℝ φ D x) (hD : UniqueDiffWithinAt ℝ D x) (hx : x ∈ D) (X : N) :
    vec (slice B φ D) D (fun y => Y (φ y)) x X =
      (B.derivative (fun z => (0,Y z)) (φ x) (fderivWithin ℝ φ D x X)).2 := by
  have h₁ := (hY.hasFDerivWithinAt.comp x hd.hasFDerivWithinAt hφ).fderivWithin hD
  have h₂ := ((hasFDerivWithinAt_const (0:ℝ) (φ x) (Lapse.slab S)).prodMk
    hY.hasFDerivWithinAt).fderivWithin (B.unique _ (hφ hx))
  rw [Lapse.Fields.derivative,add_apply,h₂,vec]
  change fderivWithin ℝ (Y ∘ φ) D x X + _ = _
  rw [h₁]
  rfl

/-- The derivative along a map of a slice tensor of the slab. -/
theorem ten_along {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ}
    (hR : DifferentiableWithinAt ℝ R (Lapse.slab S) (φ x)) (hφ : MapsTo φ D (Lapse.slab S))
    (hd : DifferentiableWithinAt ℝ φ D x) (hD : UniqueDiffWithinAt ℝ D x) (hx : x ∈ D) (X : N) :
    ten (slice B φ D) D (fun y => R (φ y)) x X =
      ten (slice B id (Lapse.slab S)) (Lapse.slab S) R (φ x) (fderivWithin ℝ φ D x X) := by
  have h₁ := (hR.hasFDerivWithinAt.comp x hd.hasFDerivWithinAt hφ).fderivWithin hD
  have h₂ : slice B id (Lapse.slab S) (φ x) (fderivWithin ℝ φ D x X) = slice B φ D x X := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [slice_apply,slab_deriv B.length (hφ hx)]
    rfl
  rw [ten,ten,h₂]
  change fderivWithin ℝ (R ∘ φ) D x X - _ = _
  rw [h₁]
  rfl

end Framed

/-! ## The bound for the phase -/

section Phase

variable {Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) {φ : N → ChartPoint} {D : Set N}
    {x : N}

theorem V_diff {z : ChartPoint} (hz : z ∈ Lapse.slab S) :
    DifferentiableWithinAt ℝ (V B C.U) (Lapse.slab S) z :=
  (C.V_smooth.smooth z hz).differentiableWithinAt (by simp)

/-- The splitting `E = ℝV ⊕ P` along a map into the slab. -/
theorem splitting (hφ : MapsTo φ D (Lapse.slab S)) (hd : DifferentiableWithinAt ℝ φ D x)
    (hD : UniqueDiffWithinAt ℝ D x) (hx : x ∈ D) :
    Normal (slice B.toFramed φ D) (fun y => B.g (φ y)) (fun y => V B C.U (φ y)) D x :=
  normal_along (fun _ hz => V_diff C hz) (fun _ hz => C.V_unit hz) hφ hd hD hx

/-- The vector `w_X = ∇^E_X V` in a direction of the slab. -/
def turn (z X : ChartPoint) : ChartSpace := (B.derivative (fun z => (0,V B C.U z)) z X).2

theorem turn_along (hφ : MapsTo φ D (Lapse.slab S)) (hd : DifferentiableWithinAt ℝ φ D x)
    (hD : UniqueDiffWithinAt ℝ D x) (hx : x ∈ D) (X : N) :
    vec (slice B.toFramed φ D) D (fun y => V B C.U (φ y)) x X =
      turn C (φ x) (fderivWithin ℝ φ D x X) :=
  vec_along (V_diff C (hφ hx)) hφ hd hD hx X

/-- The induced derivative `D'` on `ℝ ⊕ P` along a map into the slab. -/
def induced (φ : N → ChartPoint) (D : Set N) (G : N → (ℝ × ChartSpace) [×r]→L[ℝ] ℝ) (x X : N) :
    (ℝ × ChartSpace) [×r]→L[ℝ] ℝ :=
  sourceTen (slice B.toFramed φ D) (fun y => B.g (φ y)) (fun y => V B C.U (φ y)) D G x X

/-- The insertion `J^*R` of `J(r,Y) = rV + Y` in every slot. -/
def insertion (φ : N → ChartPoint) (R : N → ChartSpace [×r]→L[ℝ] ℝ) :
    N → (ℝ × ChartSpace) [×r]→L[ℝ] ℝ := pull (fun y => join (V B C.U (φ y))) R

/-- The error `D'_X(J^*R) - J^*(∇^E_X R)`. -/
def mismatch (φ : N → ChartPoint) (D : Set N) (R : N → ChartSpace [×r]→L[ℝ] ℝ) (x X : N) :
    (ℝ × ChartSpace) [×r]→L[ℝ] ℝ :=
  induced C φ D (insertion C φ R) x X - (ten (slice B.toFramed φ D) D R x
    X).compContinuousLinearMap fun _ => join (V B C.U (φ x))

section Bounds

variable (hφ : MapsTo φ D (Lapse.slab S)) (hd : DifferentiableWithinAt ℝ φ D x)
    (hD : UniqueDiffWithinAt ℝ D x) (hx : x ∈ D) {f : Fin 2 → ChartSpace}
    (hf : ScreenPair (B.g (φ x)) (V B C.U (φ x)) f) {e : Fin 3 → ChartSpace}
    (he : Ortho (B.g (φ x)) e)
include hφ hd hD hx hf he

/-- `|D'_X(J^*R) - J^*(∇^E_X R)| ≤ m|w_X||R|`, for a tensor along a map into the slab. -/
theorem projection_bound {R : N → ChartSpace [×r]→L[ℝ] ℝ} (hR : DifferentiableWithinAt ℝ R D x)
    (X : N) : size (lifted f) (mismatch C φ D R x X) ≤
      r * (length B (φ x) (turn C (φ x) (fderivWithin ℝ φ D x X)) * size e (R x)) := by
  have h := (splitting C hφ hd hD hx).size_error (by simp) hf he hR X
  rwa [turn_along C hφ hd hD hx] at h

/-- The same bound on any block. The derivative of the block is the block of the derivative. -/
theorem block_bound {R : N → ChartSpace [×r]→L[ℝ] ℝ} (hR : DifferentiableWithinAt ℝ R D x)
    (c : Fin r → Part) (X : N) : size (lifted f) (induced C φ D (fun y =>
        (insertion C φ R y).compContinuousLinearMap fun i => (c i).map) x X -
      ((ten (slice B.toFramed φ D) D R x X).compContinuousLinearMap fun _ =>
        join (V B C.U (φ x))).compContinuousLinearMap fun i => (c i).map) ≤
      r * (length B (φ x) (turn C (φ x) (fderivWithin ℝ φ D x X)) * size e (R x)) := by
  have h := (splitting C hφ hd hD hx).part_error (by simp) hf he hR c X
  rwa [turn_along C hφ hd hD hx] at h

/-- The same bound on the whole row with first argument `(1,0)`. -/
theorem row_bound {R : N → ChartSpace [×r+1]→L[ℝ] ℝ} (hR : DifferentiableWithinAt ℝ R D x)
    (X : N) : size (lifted f) (induced C φ D (fun y => (insertion C φ R y).curryLeft (1,0)) x X -
      ((ten (slice B.toFramed φ D) D R x X).compContinuousLinearMap fun _ =>
        join (V B C.U (φ x))).curryLeft (1,0)) ≤
      (r+1 : ℕ) * (length B (φ x) (turn C (φ x) (fderivWithin ℝ φ D x X)) * size e (R x)) := by
  have h := (splitting C hφ hd hD hx).row_error (by simp) hf he hR X
  rwa [turn_along C hφ hd hD hx] at h

end Bounds

/-- The bound over the closed slab, in every spacetime direction. -/
theorem slab_bound {z : ChartPoint} (hz : z ∈ Lapse.slab S) {f : Fin 2 → ChartSpace}
    (hf : ScreenPair (B.g z) (V B C.U z) f) {e : Fin 3 → ChartSpace} (he : Ortho (B.g z) e)
    {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ} (hR : ContDiffOn ℝ ∞ R (Lapse.slab S))
    (X : ChartPoint) : size (lifted f) (mismatch C id (Lapse.slab S) R z X) ≤
      r * (length B z (turn C z X) * size e (R z)) := by
  have h := projection_bound C (mapsTo_id _) differentiableWithinAt_id (B.unique z hz) hz hf he
    ((hR z hz).differentiableWithinAt (by simp)) X
  rwa [slab_deriv B.length hz] at h

end Phase
end Curvature.Optical.FixedFace.Projection
