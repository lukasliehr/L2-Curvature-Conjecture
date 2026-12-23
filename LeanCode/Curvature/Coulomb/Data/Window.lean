import Curvature.Coulomb.Data.Family
import Curvature.Coulomb.Data.Frames
import Curvature.Coulomb.Window.DivergenceTrace
import Curvature.Coulomb.Window.Paths
import Curvature.Geometry.ComparableCoordinates
import Curvature.Optical.NormalizedPhase.SliceRiemannian

/-!
# Data for a normal Coulomb window

Definition `st:fm043-1:window-data`. For `a < b` a window is a normal product `-n²dt² + g(t)` on
`[a,b] × ℝ³` with a smooth spatial orthonormal frame. For `a = b` it is a metric and a frame on
the single slice, and the lapse plays no role. The requirements (1), (2), (3) use the coordinate
arrays, the paths in `C_b^r` and `Hᵐ` for `dx`, and constant extension on the singleton.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X)
open Optical
open Optical.NormalData (Event)
open Chart (Form)
open CoordinateDensity (matrix)
open Sobolev (axis classicalGradient Gradient)
open Window (BoundedPath SobolevPath)

local notation "I" => 𝓘(ℝ, X)

/-- Metrics `g(t)`, lapse and orthonormal spatial frame on `[a,b] × ℝ³`, smooth up to the time
faces. On a singleton there is no condition on the lapse. -/
structure FrameFamily (a b : ℝ) where
  n : Event → ℝ
  h : Event → Form X
  E : Fin 3 → Event → X
  le : a ≤ b
  smooth_h : FamilySmooth a b h
  smooth_E : ∀ j, FamilySmooth a b (E j)
  symm : ∀ t ∈ Icc a b, ∀ x v w, h (t,x) v w = h (t,x) w v
  pos : ∀ t ∈ Icc a b, ∀ x v, v ≠ 0 → 0 < h (t,x) v v
  ortho : ∀ t ∈ Icc a b, ∀ x i j, h (t,x) (E i (t,x)) (E j (t,x)) = if i = j then 1 else 0
  smooth_n : a < b → Slab.Smooth (Icc a b) n
  lapse : a < b → ∀ t ∈ Icc a b, ∀ x, 0 < n (t,x) ∧ n (t,x) ≤ 1

namespace FrameFamily

variable {a b t : ℝ} (W : FrameFamily a b)

/-- The slice metric `g(t)`. -/
def metric (t : ℝ) : BilinearField I X := fun x => W.h (t,x)

/-- The slice frame `E(t)`. -/
def frame (t : ℝ) (j : Fin 3) : TangentField X X := fun x => W.E j (t,x)

variable (ht : t ∈ Icc a b)

theorem riemannian (ht : t ∈ Icc a b) : IsRiemannian I (W.metric t) :=
  NormalizedPhase.riemannian_of_smooth (H := fun x => W.h (t,x)) (W.smooth_h.slice W.le ht)
    (W.symm t ht) (W.pos t ht)

theorem isFrame (ht : t ∈ Icc a b) : Frame (W.metric t) (W.frame t) where
  smooth j := by
    refine (contMDiffOn_vectorSpace_iff_contDiffOn (V := fun x => W.E j (t,x))).mpr ?_
    exact ((W.smooth_E j).slice W.le ht).contDiffOn
  orthonormal p j k := W.ortho t ht p j k

/-- The coordinate array `(g_ij)`. -/
def array (t : ℝ) (x : X) : Mat₃ := matrix (W.metric t) x

/-- The external one-form `Γ_ab(Y) = g(∇_Y E_b,E_a)` of a slice. -/
def connection (t : ℝ) : Field X Mat₃ 1 :=
  if ht : t ∈ Icc a b then rotational (W.riemannian ht).toSmoothMetric (W.frame t) else 0

theorem connection_eq (ht : t ∈ Icc a b) :
    W.connection t = rotational (W.riemannian ht).toSmoothMetric (W.frame t) := dif_pos ht

theorem connection_apply (ht : t ∈ Icc a b) (x : X) (v : Fin 1 → X) (i j : Fin 3) :
    W.connection t x v i j = W.h (t,x)
      ((W.riemannian ht).toSmoothMetric.vectorDerivative (W.frame t j) x (v 0)) (W.E i (t,x)) := by
  rw [W.connection_eq ht]
  exact rotational_apply _ _ _ _ _ _

/-- For `a < b` the normal product `-n²dt² + g`. -/
def slab (hab : a < b) : SlabMetric (Time.Domain.closedInterval hab) where
  n := W.n
  h := W.h
  smooth_n := W.smooth_n hab
  smooth_h := (familySmooth_iff hab).mp W.smooth_h
  n_pos hp := (W.lapse hab _ hp.1 _).1
  h_symm hp := W.symm _ hp.1 _
  h_pos hp := W.pos _ hp.1 _

end FrameFamily

/-- A normal Coulomb window on `[a,b]` with the constants `C_S, K, C_A`. -/
structure WindowData (a b C_S K C_A : ℝ) extends FrameFamily a b where
  one_le_S : 1 ≤ C_S
  one_le_K : 1 ≤ K
  one_le_A : 1 ≤ C_A
  comparable : ∃ Λ, 1 ≤ Λ ∧ ∀ t ∈ Icc a b, MetricWeights.Comparable (toFrameFamily.metric t) Λ
  sobolev : ∀ t (ht : t ∈ Icc a b), IsSobolev (toFrameFamily.riemannian ht) C_S
  ricci : ∀ t (ht : t ∈ Icc a b), IsRicci (toFrameFamily.riemannian ht) K
  exhausted : ∀ t (ht : t ∈ Icc a b), IsExhausted (toFrameFamily.riemannian ht) C_A
  bounded_metric : ∀ r, BoundedPath a b ⊤ r toFrameFamily.array
  bounded_inverse : ∀ r, BoundedPath a b ⊤ r fun t x => (toFrameFamily.array t x)⁻¹
  bounded_lapse : a < b → ∀ r, BoundedPath a b ⊤ r fun t x => n (t,x)
  bounded_reciprocal : a < b → ∀ r, BoundedPath a b ⊤ r fun t x => (n (t,x))⁻¹
  gradient_path : ∀ m, SobolevPath a b ⊤ m fun t => classicalGradient (toFrameFamily.array t)
  connection_path : ∀ m, SobolevPath a b ⊤ m fun t => components (toFrameFamily.connection t)

namespace WindowData

variable {a b C_S K C_A t : ℝ} (W : WindowData a b C_S K C_A)

/-- Each slice satisfies the standing assumptions on a slice: it is connected and complete. -/
theorem slice (ht : t ∈ Icc a b) : IsSlice (W.riemannian ht) := by
  obtain ⟨Λ,hΛ,h⟩ := W.comparable
  exact ⟨inferInstanceAs (ConnectedSpace X),
    (ComparableCoordinates.complete (W.riemannian ht) hΛ (h t ht)).2.2.2.2⟩

/-- Restriction to a single time. -/
def restrict (ht : t ∈ Icc a b) : WindowData t t C_S K C_A where
  n := W.n
  h := W.h
  E := W.E
  le := le_rfl
  smooth_h := familySmooth_singleton.mpr (W.smooth_h.slice W.le ht)
  smooth_E j := familySmooth_singleton.mpr ((W.smooth_E j).slice W.le ht)
  symm s hs := W.symm s (le_antisymm hs.2 hs.1 ▸ ht)
  pos s hs := W.pos s (le_antisymm hs.2 hs.1 ▸ ht)
  ortho s hs := W.ortho s (le_antisymm hs.2 hs.1 ▸ ht)
  smooth_n h := absurd h (lt_irrefl _)
  lapse h := absurd h (lt_irrefl _)
  one_le_S := W.one_le_S
  one_le_K := W.one_le_K
  one_le_A := W.one_le_A
  comparable := by
    obtain ⟨Λ,hΛ,h⟩ := W.comparable
    exact ⟨Λ,hΛ,fun s hs => h s (le_antisymm hs.2 hs.1 ▸ ht)⟩
  sobolev s hs := W.sobolev s (le_antisymm hs.2 hs.1 ▸ ht)
  ricci s hs := W.ricci s (le_antisymm hs.2 hs.1 ▸ ht)
  exhausted s hs := W.exhausted s (le_antisymm hs.2 hs.1 ▸ ht)
  bounded_metric r := by
    obtain ⟨F,-,h⟩ := W.bounded_metric r
    exact ⟨F,Connection.Buffer.path_singleton _ _ _,fun s hs => h s (le_antisymm hs.2 hs.1 ▸ ht)⟩
  bounded_inverse r := by
    obtain ⟨F,-,h⟩ := W.bounded_inverse r
    exact ⟨F,Connection.Buffer.path_singleton _ _ _,fun s hs => h s (le_antisymm hs.2 hs.1 ▸ ht)⟩
  bounded_lapse h := absurd h (lt_irrefl _)
  bounded_reciprocal h := absurd h (lt_irrefl _)
  gradient_path m := by
    obtain ⟨F,-,h⟩ := W.gradient_path m
    exact ⟨F,Connection.Buffer.path_singleton _ _ _,fun s hs => h s (le_antisymm hs.2 hs.1 ▸ ht)⟩
  connection_path m := by
    obtain ⟨F,-,h⟩ := W.connection_path m
    refine ⟨F,Connection.Buffer.path_singleton _ _ _,fun s hs => ?_⟩
    have hs' : s ∈ Icc a b := le_antisymm hs.2 hs.1 ▸ ht
    refine (h s hs').trans (.of_eq (congrArg components ?_))
    rw [W.connection_eq hs',FrameFamily.connection_eq _ hs]
    rfl

end WindowData
end Curvature.Coulomb
