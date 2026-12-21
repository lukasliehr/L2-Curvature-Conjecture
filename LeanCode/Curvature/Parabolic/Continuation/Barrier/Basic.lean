import Curvature.Parabolic.Translation.Regular
import Curvature.Parabolic.Continuation.Maximum
import Curvature.Parabolic.Continuation.Weight

/-!
# Data for comparison on the plane

Lemma `st:zero-strip:barrier`. The time derivative only enters the
estimate through its one-sided value at a maximum. Continuity of the
spatial derivatives is needed only on individual slices.
-/

open Filter Metric Set
open scoped Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation.Barrier
open Sobolev (axis)
open Graph (Plane Label slope hessian)

theorem spatial_two {J : Set ℝ} {w : Label → ℝ} (h : Graph.SpatialRegular J w)
    {t : ℝ} (ht : t ∈ J) : ContDiff ℝ 2 (fun y => w (t,y)) := by
  let A := fun i y => Graph.spatial i w (t,y)
  have he : fderiv ℝ (fun y => w (t,y)) = fun x => Translation.columns (fun i => A i x) := by
    funext x
    exact (Translation.partial_derivative (f := fun y => w (t,y)) (A := A) isOpen_univ
      (fun i => (h.contDiff_partial ht i).continuous.continuousOn)
      (fun i y hy => h.first i (t,y) ⟨ht,hy⟩) (mem_univ x)).fderiv
  rw [show (2 : ℕ∞ω) = 1+1 by norm_num,contDiff_succ_iff_fderiv,he]
  refine ⟨(h.contDiff_slice ht).differentiable one_ne_zero,by simp,?_⟩
  have ha (i) : ContDiffOn ℝ ((1:ℕ) : ℕ∞ω) (A i) univ := by
    simpa only [Nat.cast_one] using (h.contDiff_partial ht i).contDiffOn (s := univ)
  simpa only [Nat.cast_one] using contDiffOn_univ.mp (Translation.columns_smooth ha)

structure Data (a b K N M : ℝ) (Ω : Set Plane) (w dt : Label → ℝ)
    (A : Label → RicciCoordinates.Mat 2) : Prop where
  lt : a < b
  open_Ω : IsOpen Ω
  hK : 1 ≤ K
  hN : 0 ≤ N
  hM : 0 ≤ M
  bounded : ∃ B, ∀ t ∈ Icc a b, ∀ y, |w (t,y)| ≤ B
  continuous : ContinuousOn w (Graph.strip (Icc a b))
  spatial : ∀ t ∈ Icc a b, ContDiff ℝ 2 (fun y => w (t,y))
  time : ∀ t ∈ Icc a b, ∀ y, HasDerivWithinAt (fun s => w (s,y)) (dt (t,y)) (Icc a b) t
  initial : ∀ y, w (a,y) = 0
  outside : ∀ t ∈ Icc a b, ∀ y, y ∉ Ω → |w (t,y)| ≤ M * Weight.power (-N) y
  posDef : ∀ t ∈ Icc a b, ∀ y ∈ Ω, (A (t,y)).PosDef
  entry : ∀ t ∈ Icc a b, ∀ y ∈ Ω, ∀ i j, |A (t,y) i j| ≤ K
  inequality : ∀ t ∈ Icc a b, ∀ y ∈ Ω,
    |dt (t,y) - ∑ i, ∑ j, A (t,y) i j * hessian w (t,y) i j| ≤
      K * (|w (t,y)| + ‖slope w (t,y)‖)

end Curvature.Parabolic.Continuation.Barrier
