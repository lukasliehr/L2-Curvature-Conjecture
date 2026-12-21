import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Trace

/-!
# Recovering the full tangential derivative of the tensor

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). Resolve
the derivative direction into graph columns. The next slot ranges
over all ambient directions and requires the separate normal term.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Elliptic

open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form Mat)
open Continuity (length frame times box)
open Norms (magnitude)
open Sobolev (axis)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {s : ℝ} {T : Ambient → AmbientTensor 0 2}

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

private theorem expand_bound (X : Fin 2 → Ambient) (A : Ambient →L[ℝ] Ambient →L[ℝ] Ambient)
    (c d : Fin 2 → ℝ) (hc : ∀ i, |c i| ≤ 2) (hd : ∀ j, |d j| ≤ 2) :
    ‖A (∑ i, c i • X i) (∑ j, d j • X j)‖ ≤ 4 * total (fun i j => A (X i) (X j)) := by
  rw [map_sum A,sum_apply,total,Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_sum,Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul,map_smul,smul_apply,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul (hd j) (hc i) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
      (norm_nonneg _)

include H

theorem block_bound (w : Sphere) (hs : s ∈ times 2) (y : Plane)
    (A : Ambient →L[ℝ] Ambient →L[ℝ] Ambient) (R : Block) (i j : Fin 2) :
    let x := F.X w (s,y)
    let e := F.leafFrame g w x
    let X := fun l => column F w s l y
    length (g x) (A (e i) (e j)) ≤
      8 * (total R + total (R - fun a b => A (X a) (X b))) := by
  intro x e X
  obtain ⟨c,hc,hi⟩ := leaf_columns (w := w) H hs y i
  obtain ⟨d,hd,hj⟩ := leaf_columns (w := w) H hs y j
  have he : ‖A (e i) (e j)‖ ≤ 4 * total (fun a b => A (X a) (X b)) := by
    change ‖A (F.leafFrame g w (F.X w (s,y)) i) (F.leafFrame g w (F.X w (s,y)) j)‖ ≤ _
    rw [hi,hj]
    exact expand_bound X A c d hc hd
  refine (length_le_norm H.ambient x _).trans ?_
  exact (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (total_bound R _) (by norm_num))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem covTwo_split {x : Ambient} (hx : x ∈ F.S w) (A : AmbientTensor 0 2) :
    Norms.length (g x) A ^ 2 =
      (∑ j, length (g x) (sharp (g x) A (F.leafFrame g w x j)) ^ 2) +
      length (g x) (sharp (g x) A (F.N g w x)) ^ 2 := by
  rw [covTwo_sq (H.ambient.data.positive x)]
  simp_rw [LapseMultipliers.length_sq (H.ambient.data.positive x)]
  exact LapseMultipliers.split H hx ((form (g x)).bilinearComp (sharp (g x) A) (sharp (g x) A))

omit H in
private theorem sum_bound {f : Fin 2 → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ i, f i ≤ 2 * (8 * b) ^ 2 + a ^ 2) :
    √(∑ i, f i) ≤ 32 * (a + b) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith only [mul_nonneg ha hb,sq_nonneg a,sq_nonneg b]

theorem tensorP_le (hT : Regular (F.S w) T) (hs : s ∈ times 2) (y : Plane) (R : Block) :
    let x := F.X w (s,y)
    let X := fun i => column F w s i y
    F.tensorPLength g w T x ≤ 32 * (F.tensorPLength g w (normalForm F g w T) x +
      magnitude g (F.thetaArray g w) x * magnitude g T x +
      (∑ i, ∑ j, ‖R i j‖) + (∑ i, ∑ j, ‖R i j - J F g w T x (X i) (X j)‖)) := by
  intro x X
  have hx : x ∈ F.S w := F.mem w ⟨hs,trivial⟩
  let e := F.leafFrame g w x
  let a := F.tensorPLength g w (normalForm F g w T) x +
    magnitude g (F.thetaArray g w) x * magnitude g T x
  let b := total R + total (R - fun i j => J F g w T x (X i) (X j))
  have ha : 0 ≤ a := add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (Norms.length_nonneg _ _) (Norms.length_nonneg _ _))
  have hb : 0 ≤ b := add_nonneg (total_nonneg _) (total_nonneg _)
  rw [add_assoc a]
  refine sum_bound ha hb fun i => ?_
  rw [covTwo_split H hx]
  have hn := J_normal_le H hT hx (e i) (F.frame_du w g H.inverse hx i)
  rw [show length (g x) (e i) = 1 from leaf_length H hx i,mul_one] at hn
  refine add_le_add ?_ (pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2)
  have he (j) : length (g x) (J F g w T x (e i) (e j)) ≤ 8 * b :=
    block_bound H w hs y (JLinear F g w T x) R i j
  exact (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    pow_le_pow_left₀ (show 0 ≤ length (g x) (J F g w T x (e i) (e j)) from Real.sqrt_nonneg _)
      (he j) 2).trans_eq (by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        rfl)

end Curvature.Initial.ForcedStrip.VectorTrace.Elliptic
