import Curvature.Extension.Classical.Residual.Connection

/-!
# The scalar and momentum constraint maps

All contractions take place in the ordered Hilbert spaces. The raw
Cartesian formulas with weak partial derivatives are recovered almost
everywhere. This establishes that the ball is in the domain of the
coupled residual.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

noncomputable section

namespace Curvature.Extension.Classical.Residual

open Weighted

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

def times (u v : T ℝ) : Z ℝ := mulTT scalarMul u v

def ricciEntry (l j : Spatial) (y : Input) : Z ℝ :=
  (∑ i, (dT ℝ i (connection i j l y) - dT ℝ j (connection i i l y))) +
  ∑ i, ∑ a, (times (connection i i a y) (connection a j l y) -
    times (connection i j a y) (connection a i l y))

def scalar (y : Input) : Z ℝ :=
  ∑ l, ∑ j, liftZ l j y (ricciEntry l j y)

def square (y : Input) : Z ℝ :=
  ∑ i, ∑ a, ∑ j, ∑ b,
    liftZ i a y (liftZ j b y (times (kEntry i j y) (kEntry a b y)))

def covariant (i l j : Spatial) (y : Input) : Z ℝ :=
  dT ℝ i (kEntry l j y) -
    ∑ a, (times (connection a i l y) (kEntry a j y) + times (connection a i j y) (kEntry l a y))

def momentum (j : Spatial) (y : Input) : Z ℝ :=
  ∑ i, ∑ l, liftZ i l y (covariant i l j y)

def Phi (y : Input) : Y :=
  WithLp.toLp 2 (scalar y - square y, assembleZ (fun j => momentum j y))

def F (y : Input) : Y := L0 y.fst - Phi y

def N (z : Correction) : Y := F (WithLp.toLp 1 (z, 0))

variable {y : Input}

theorem realizes_times {u v : T ℝ} {a b : X → ℝ} (hu : Realizes u a) (hv : Realizes v b) :
    Realizes (times u v) (fun x => a x * b x) :=
  hu.prodTT hv scalarMul

theorem realizes_scalar (hy : y ∈ ball (0 : Input) τ) :
    Realizes (scalar y) (scalarCurvature weakD (metric y.fst y.snd)) := by
  unfold scalar scalarCurvature
  dsimp only
  apply Realizes.sum
  intro l
  apply Realizes.sum
  intro j
  apply realizes_liftZ hy
  unfold ricciEntry
  apply Realizes.add
  · apply Realizes.sum
    intro i
    exact ((realizes_connection hy i j l).derivative_T i).2.sub
      ((realizes_connection hy i i l).derivative_T j).2
  · apply Realizes.sum
    intro i
    apply Realizes.sum
    intro a
    exact (realizes_times (realizes_connection hy i i a) (realizes_connection hy a j l)).sub
      (realizes_times (realizes_connection hy i j a) (realizes_connection hy a i l))

theorem realizes_square (hy : y ∈ ball (0 : Input) τ) :
    Realizes (square y) (normKsq (metric y.fst y.snd) (joinedK y.fst y.snd)) := by
  unfold square normKsq
  apply Realizes.sum
  intro i
  apply Realizes.sum
  intro a
  apply Realizes.sum
  intro j
  apply Realizes.sum
  intro b
  apply (realizes_liftZ hy i a (realizes_liftZ hy j b
    (realizes_times (realizes_kEntry hy i j) (realizes_kEntry hy a b)))).congr
  intro x
  simp only [mul_assoc]

theorem realizes_momentum (hy : y ∈ ball (0 : Input) τ) (j : Spatial) :
    Realizes (momentum j y)
      (fun x => divergence weakD (metric y.fst y.snd) (joinedK y.fst y.snd) x j) := by
  unfold momentum divergence
  dsimp only [WithLp.ofLp_toLp]
  apply Realizes.sum
  intro i
  apply Realizes.sum
  intro l
  apply realizes_liftZ hy
  unfold covariant
  apply Realizes.sub ((realizes_kEntry hy l j).derivative_T i).2
  apply Realizes.sum
  intro a
  exact (realizes_times (realizes_connection hy a i l) (realizes_kEntry hy a j)).add
    (realizes_times (realizes_connection hy a i j) (realizes_kEntry hy l a))

theorem represents_Phi (hy : y ∈ ball (0 : Input) τ) :
    RepresentsY (Phi y) (PhiRaw y.fst y.snd) := by
  let v (j : Spatial) (x : X) := divergence weakD (metric y.fst y.snd)
    (joinedK y.fst y.snd) x j
  have ha := ((realizes_scalar hy).sub (realizes_square hy)).ae
  have hb := assembleZ_repr (fun j => momentum j y) v (fun j => (realizes_momentum hy j).ae)
  constructor
  · exact ha
  · exact hb

theorem domain (hy : y ∈ ball (0 : Input) τ) : PhiDomain y.fst y.snd :=
  ⟨weak_data hy, Phi y, represents_Phi hy⟩

theorem Phi_eq (hy : y ∈ ball (0 : Input) τ) : Phi y = phiValue (domain hy) :=
  (represents_Phi hy).unique (phiValue_spec (domain hy))

theorem represents_F (hy : y ∈ ball (0 : Input) τ) :
    RepresentsY (F y) (FRaw y.fst y.snd) := by
  have ha := L0_repr y.fst
  have hb := represents_Phi hy
  have hl := (repr_sub (L0 y.fst).fst (Phi y).fst).trans (ha.1.sub hb.1)
  have hr := (repr_sub (L0 y.fst).snd (Phi y).snd).trans (ha.2.sub hb.2)
  exact ⟨hl, hr⟩

end Curvature.Extension.Classical.Residual
