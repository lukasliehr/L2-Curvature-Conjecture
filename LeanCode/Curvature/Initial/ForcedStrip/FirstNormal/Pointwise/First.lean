import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Closed
import Curvature.Initial.ForcedStrip.LapseMultipliers.Derivative

/-!
# First derivative bound for the angular normal

In Lemma 49.22 (`st:initial-angular:W-bounds`), keep the term
involving the normal component of the projected gradient variation.
All estimates use the lower lapse bound only at the given point.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open Sobolev (sum_coord_axis axis)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open LapseMultipliers (length_sq)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "v₁" => F.v w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "α" => F.alpha g w
local notation "p" => F.dP g w (F.a g w)
local notation "L" => F.leafFrame g w
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


private def vectorFrame (G : Mat 3) : Ambient →ₗ[ℝ] AmbientTensor 1 0 :=
  (toFrame G).comp LapseMultipliers.vector.toLinearMap

theorem length_add {G : Mat 3} (hp : G.PosDef) (u z : Ambient) :
    length G (u+z) ≤ length G u + length G z := by
  simp only [← LapseMultipliers.vector_length hp]
  change ‖vectorFrame G (u+z)‖ ≤ ‖vectorFrame G u‖ + ‖vectorFrame G z‖
  rw [map_add]
  exact norm_add_le ..

theorem length_sub {G : Mat 3} (hp : G.PosDef) (u z : Ambient) :
    length G (u-z) ≤ length G u + length G z := by
  simp only [← LapseMultipliers.vector_length hp]
  change ‖vectorFrame G (u-z)‖ ≤ ‖vectorFrame G u‖ + ‖vectorFrame G z‖
  rw [map_sub]
  exact norm_sub_le ..

theorem length_neg {G : Mat 3} (hp : G.PosDef) (u : Ambient) :
    length G (-u) = length G u := by
  simp only [← LapseMultipliers.vector_length hp]
  change ‖vectorFrame G (-u)‖ = ‖vectorFrame G u‖
  rw [map_neg,norm_neg]

theorem sum_two {b : ℝ} (hb : 0 ≤ b) {f : Fin 2 → ℝ}
    (hn : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ b) : √(∑ i, f i ^ 2) ≤ 2 * b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hn i) (h i) 2).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith only [sq_nonneg b]

theorem inv_bound {b : ℝ} (h : 1/2 ≤ b) : b⁻¹ ≤ 2 :=
  (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) h).trans_eq (by norm_num)

include H

theorem alpha_le (hx : x ∈ F.S w) (ha : 1/2 ≤ a x) :
    length (g x) (α x) ≤ 2 * vectorSize g p x := by
  rw [H.alpha_eq hx,LapseMultipliers.length_smul (H.ambient.data.positive x),
    abs_neg,abs_of_pos (inv_pos.mpr (H.inverse.a_pos H.ambient.data.positive w hx))]
  exact mul_le_mul_of_nonneg_right (inv_bound ha) (Real.sqrt_nonneg _)

theorem tangent_le (hx : x ∈ F.S w) (ha : 1/2 ≤ a x) :
    F.vectorPLength g w W x ≤ 2 * (magnitude g T x + 2 * vectorSize g W x * vectorSize g p x) := by
  have hp := H.ambient.data.positive x
  have hu (i : Fin 2) : length (g x) (F.vectorD g w W x (L x i)) ≤
      magnitude g T x + 2 * vectorSize g W x * vectorSize g p x := by
    rw [tangent_eq H d hx _ (F.frame_du w g H.inverse hx i),B_apply]
    have h₁ := sharp_le hp (T x) (L x i)
    have h₂ := form_le hp (W x) (L x i)
    rw [leaf_length H hx,mul_one] at h₁ h₂
    refine (length_add hp ..).trans (add_le_add h₁ ?_)
    rw [LapseMultipliers.length_smul hp]
    exact (mul_le_mul h₂ (alpha_le H hx ha) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (by unfold vectorSize; ring)
  exact sum_two ((Real.sqrt_nonneg _).trans (hu 0)) (fun _ => Real.sqrt_nonneg _) hu

theorem normal_estimate (hx : x ∈ F.S w) (ha : 1/2 ≤ a x) :
    vectorSize g (F.vectorN g w W) x ≤
      magnitude g θ x * vectorSize g W x + 2 * vectorSize g (F.dP g w v₁) x +
      2 * |F.q g w x| * vectorSize g W x +
      2 * (vectorSize g W x * vectorSize g p x) +
      4 * |v₁ x| * vectorSize g p x := by
  have hp := H.ambient.data.positive x
  have hi := inv_bound ha
  have hn := inv_pos.mpr (H.inverse.a_pos H.ambient.data.positive w hx)
  rw [vectorSize,normal_eq H d hx]
  refine (length_add hp ..).trans (add_le_add
    ((length_add hp ..).trans (add_le_add
      ((length_add hp ..).trans (add_le_add
        ((length_sub hp ..).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
  · rw [length_neg hp]
    exact shape_le H x (W x)
  · rw [LapseMultipliers.length_smul hp,abs_of_pos hn]
    exact mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _)
  · rw [LapseMultipliers.length_smul hp,abs_mul,abs_of_pos hn]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
      (Real.sqrt_nonneg _)
  · rw [LapseMultipliers.length_smul hp,normal_length H hx,mul_one,abs_mul,abs_of_pos hn]
    exact mul_le_mul hi (form_le hp _ _) (abs_nonneg _) (by norm_num)
  · rw [LapseMultipliers.length_smul hp,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hi' : (a x)⁻¹ ^ 2 ≤ 4 := (pow_le_pow_left₀ hn.le hi 2).trans_eq (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi' (abs_nonneg _))
      (Real.sqrt_nonneg _)

omit H in
private theorem combine {d t v z W₀ b q : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hz : 0 ≤ z) (hw : 0 ≤ W₀) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    2 * (d + 2 * W₀ * b) +
      (t * W₀ + 2 * z + 2 * q * W₀ + 2 * (W₀ * b) + 4 * v * b) ≤
    16 * (d + z + v * b + W₀ * (t + b + q)) := by
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem derivative_le (hx : x ∈ F.S w) (ha : 1/2 ≤ a x) :
    F.vectorDLength g w W x ≤ 16 * (magnitude g T x + vectorSize g (F.dP g w v₁) x +
      |v₁ x| * vectorSize g p x + vectorSize g W x *
        (magnitude g θ x + vectorSize g p x + |F.q g w x|)) := by
  have ht : 0 ≤ F.vectorPLength g w W x := Real.sqrt_nonneg _
  have hn : 0 ≤ vectorSize g (F.vectorN g w W) x := Real.sqrt_nonneg _
  have h : F.vectorDLength g w W x ≤
      F.vectorPLength g w W x + vectorSize g (F.vectorN g w W) x := by
    apply le_of_sq_le_sq _ (add_nonneg ht hn)
    rw [LapseMultipliers.derivative_sq H hx]
    unfold vectorSize at *
    nlinarith only [mul_nonneg ht hn]
  exact h.trans ((add_le_add (tangent_le H d hx ha) (normal_estimate H d hx ha)).trans
    (combine (Norms.length_nonneg _ _) (Norms.length_nonneg _ _) (abs_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (abs_nonneg _)))

theorem normal_le (hx : x ∈ F.S w) (ha : 1/2 ≤ a x) :
    vectorSize g (F.vectorN g w W) x ≤ 16 * (magnitude g T x + vectorSize g (F.dP g w v₁) x +
      |v₁ x| * vectorSize g p x + vectorSize g W x *
        (magnitude g θ x + vectorSize g p x + |F.q g w x|)) := by
  refine le_trans ?_ (derivative_le H d hx ha)
  apply le_of_sq_le_sq _ (show 0 ≤ F.vectorDLength g w W x from Real.sqrt_nonneg _)
  rw [LapseMultipliers.derivative_sq H hx]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Curvature.Initial.ForcedStrip.FirstNormal
