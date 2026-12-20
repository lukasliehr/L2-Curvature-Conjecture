import Curvature.Extension.Classical.Residual.Formula

/-!
# Smoothness and uniform derivative bounds for the coupled maps
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Residual

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

theorem regular_h : Regular τ h := Regular.linear (E := Input) (F := A Sym) τ h

theorem regular_W : Regular τ W := Regular.linear (E := Input) (F := T Sym) τ W

theorem regular_inverseEntry (i j : Spatial) : Regular τ (inverseEntry i j) :=
  regular_inverse.map (mapA (EuclideanSpace.proj (i,j)))

theorem regular_hEntry (i j : Spatial) : Regular τ (hEntry i j) :=
  regular_h.map (mapA (entry i j))

theorem regular_wEntry (i j : Spatial) : Regular τ (wEntry i j) :=
  regular_W.map (mapT (entry i j))

theorem regular_traceRest : Regular τ traceRest :=
  Regular.sum (fun i y => ∑ j, mulAT scalarMul (inverseEntry i j y) (wEntry i j y)) fun i =>
    Regular.sum _ fun j => (regular_inverseEntry i j).bilinear (mulAT scalarMul) (regular_wEntry i j)

theorem regular_traceFull : Regular τ traceFull := by
  have h₁ := Regular.map (E:=Input) (F:=T Sym) (G:=T ℝ) (mapT traceSym) regular_W
  exact h₁.add regular_traceRest

theorem regular_tracePart : Regular τ tracePart := by
  have h₁ := Regular.map (E:=Input) (F:=T ℝ) (G:=T Sym)
    (mapT (ContinuousLinearMap.toSpanSingleton ℝ eSym)) regular_traceFull
  have h₂ := Regular.bilinear (E:=Input) (F:=A Sym) (G:=T ℝ) (D:=T Sym)
    (mulAT scaleSym) regular_h regular_traceFull
  exact h₁.add h₂

theorem regular_k : Regular τ k := regular_W.sub (regular_tracePart.smul _)

theorem regular_kEntry (i j : Spatial) : Regular τ (kEntry i j) :=
  regular_k.map (mapT (entry i j))

theorem regular_J : Regular τ J := regular_h.pair regular_k

theorem regular_liftT (i j : Spatial) {u : Input → T ℝ} (hu : Regular τ u) :
    Regular τ (fun y => liftT i j y (u y)) :=
  (hu.smul _).add ((regular_inverseEntry i j).bilinear (mulAT scalarMul) hu)

theorem regular_liftZ (i j : Spatial) {u : Input → Z ℝ} (hu : Regular τ u) :
    Regular τ (fun y => liftZ i j y (u y)) :=
  (hu.smul _).add ((regular_inverseEntry i j).bilinear (mulAZ scalarMul) hu)

theorem regular_dh (i j l : Spatial) : Regular τ (dh i j l) :=
  (regular_hEntry j l).map (dA ℝ i)

theorem regular_lower (l i j : Spatial) : Regular τ (lower l i j) :=
  ((regular_dh i j l).add (regular_dh j i l)).sub (regular_dh l i j)

theorem regular_connection (a i j : Spatial) : Regular τ (connection a i j) :=
  (Regular.sum (fun l y => liftT a l y (lower l i j y))
    (fun l => regular_liftT a l (regular_lower l i j))).smul _


theorem regular_times {u v : Input → T ℝ} (hu : Regular τ u) (hv : Regular τ v) :
    Regular τ (fun y => times (u y) (v y)) := hu.bilinear (mulTT scalarMul) hv

theorem regular_ricci (l j : Spatial) : Regular τ (ricciEntry l j) := by
  unfold ricciEntry
  apply Regular.add
  · apply Regular.sum
    intro i
    exact ((regular_connection i j l).map (dT ℝ i)).sub
      ((regular_connection i i l).map (dT ℝ j))
  · apply Regular.sum
    intro i
    apply Regular.sum
    intro a
    exact (regular_times (regular_connection i i a) (regular_connection a j l)).sub
      (regular_times (regular_connection i j a) (regular_connection a i l))

theorem regular_scalar : Regular τ scalar := by
  unfold scalar
  apply Regular.sum
  intro l
  apply Regular.sum
  intro j
  exact regular_liftZ l j (regular_ricci l j)

theorem regular_square : Regular τ square := by
  unfold square
  apply Regular.sum
  intro i
  apply Regular.sum
  intro a
  apply Regular.sum
  intro j
  apply Regular.sum
  intro b
  exact regular_liftZ i a (regular_liftZ j b
    (regular_times (regular_kEntry i j) (regular_kEntry a b)))

theorem regular_covariant (i l j : Spatial) : Regular τ (covariant i l j) := by
  unfold covariant
  apply Regular.sub ((regular_kEntry l j).map (dT ℝ i))
  apply Regular.sum
  intro a
  exact (regular_times (regular_connection a i l) (regular_kEntry a j)).add
    (regular_times (regular_connection a i j) (regular_kEntry l a))

theorem regular_momentum (j : Spatial) : Regular τ (momentum j) := by
  unfold momentum
  apply Regular.sum
  intro i
  apply Regular.sum
  intro l
  exact regular_liftZ i l (regular_covariant i l j)

theorem regular_vector : Regular τ (fun y => assembleZ (fun j => momentum j y)) := by
  unfold assembleZ
  apply Regular.sum
  intro j
  exact (regular_momentum j).map (injectZ j)

theorem regular_Phi : Regular τ Phi :=
  (regular_scalar.sub regular_square).pair regular_vector

theorem regular_F : Regular τ F := by
  let L : Input →L[ℝ] Y := L0.comp inputCorrection
  have hl : Regular τ L := Regular.linear (E := Input) (F := Y) τ L
  exact hl.sub regular_Phi

theorem correction_norm (z : Correction) :
    ‖(WithLp.toLp 1 (z, (0:P)) : Input)‖ = ‖z‖ :=
  (input_norm _).trans ((congrArg (‖z‖ + ·) (norm_zero (E := P))).trans (add_zero _))

theorem correction_mem {z : Correction} (hz : z ∈ ball (0 : Correction) τ) :
    (WithLp.toLp 1 (z, (0:P)) : Input) ∈ ball (0 : Input) τ := by
  rw [mem_ball, dist_zero_right] at hz ⊢
  exact (correction_norm z).trans_lt hz

theorem regular_N : Regular τ N := by
  let L := Hilbert.ImplicitBall.horizontal Correction P
  have hl : Regular τ L := Regular.linear (E := Correction) (F := Input) τ L
  have hm : MapsTo L (ball (0 : Correction) τ) (ball (0 : Input) τ) :=
    fun _ hz => correction_mem hz
  exact regular_F.comp hl hm

end Curvature.Extension.Classical.Residual
