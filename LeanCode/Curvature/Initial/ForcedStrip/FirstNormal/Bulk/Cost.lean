import Curvature.Initial.ForcedStrip.FirstNormal.Bulk.Estimate

/-!
# Collecting the constants in the first normal estimate

Lemma 49.22 (`st:initial-angular:W-bounds`). Use the derivative
constant only in products already carrying the small factor. Only
the projected derivative of the first lapse variation and the
normal half-order estimate cost the full horizontal order-two norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame times dV derivativeLength)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafLp mixedLp magnitude leafH mixedH stripLp stripSup mixedComponents)
open Low (vectorSize kArray)
open VectorTrace (normalForm magnitude_continuous)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}

namespace Bulk

def totalCost (L G D H : ℝ) :=
  2 * (G + 2 * (L + L * (1+D))) +
    2 * (L + 8 * L * D) +
    2 * (2 * (8 * L * D) + (2 * (29 * L) + 4 * (64 * L))) +
    H + 7

theorem totalCost_one {L G D H : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hD : 0 ≤ D) (hH : 0 ≤ H) : 1 ≤ totalCost L G D H := by
  unfold totalCost
  exact (by norm_num : (1:ℝ) ≤ 7).trans (le_add_of_nonneg_left (by positivity))

private theorem totalCost_eq {L G D H : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hD : 0 ≤ D) (hH : 0 ≤ H) :
    let l := ENNReal.ofReal L
    let g := ENNReal.ofReal G
    let d := ENNReal.ofReal D
    let h := ENNReal.ofReal H
    ENNReal.ofReal (totalCost L G D H) =
      2 * (g + 2 * (l + l * (1+d))) +
      2 * (l + 8 * l * d) +
      2 * (2 * (8 * l * d) + (2 * (29 * l) + 4 * (64 * l))) +
      h + 7 := by
  dsimp only [totalCost]
  simp (disch := positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul,
    ENNReal.ofReal_one,ENNReal.ofReal_ofNat]

section
variable {L G D H : ℝ} {M S δ X : ℝ≥0∞}
local notation "l" => ENNReal.ofReal L
local notation "g₀" => ENNReal.ofReal G
local notation "d₀" => ENNReal.ofReal D
local notation "h₀" => ENNReal.ofReal H
local notation "A" => (l * δ)
local notation "Y" => (X + δ * S)

theorem collect (hL : 0 ≤ L) (hG : 0 ≤ G) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hm : M ≤ S) (hs : A ≤ 1) :
    2 * (g₀ * X + 2 * (A * M + A * (A * M + d₀ * S))) +
      2 * (A * M + 8 * A * (d₀ * S)) +
      2 * (2 * (8 * A * (d₀ * S)) + M * (2 * (29 * A) + 4 * (8 * A)^2)) +
      h₀ * Y + δ * (M + 2 * M + 4 * M) ≤
      ENNReal.ofReal (totalCost L G D H) * Y := by
  have ha : A * M ≤ l * Y := by
    rw [mul_assoc]
    exact mul_le_mul_right ((mul_le_mul_right hm _).trans le_add_self) _
  have hb : A * (A * M + d₀ * S) ≤ (l * (1+d₀)) * Y := by
    have hh := add_le_add ((mul_le_of_le_one_left zero_le hs).trans hm)
      (le_refl (d₀ * S))
    refine (mul_le_mul_right hh A).trans (le_trans ?_ (mul_le_mul_right le_add_self _))
    exact le_of_eq (by ring)
  have hc : 8 * A * (d₀ * S) ≤ 8 * l * d₀ * Y :=
    le_trans (le_of_eq (by ring : 8 * A * (d₀ * S) = 8 * l * d₀ * (δ*S)))
      (mul_le_mul_right le_add_self _)
  have hd : M * (2 * (29 * A) + 4 * (8 * A)^2) ≤ (2 * (29 * l) + 4 * (64 * l)) * Y := by
    have hi : (8*A)^2 ≤ 64*A := by
      rw [mul_pow,show (8:ℝ≥0∞)^2 = 64 by norm_num]
      exact mul_le_mul_right (pow_le_of_le_one zero_le hs (by decide : (2:ℕ) ≠ 0)) _
    refine (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right hi _)) _).trans ?_
    have he := mul_le_mul_right ha (2 * 29 + 4 * 64)
    exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))
  have he : δ * (M + 2 * M + 4 * M) ≤ 7 * Y := by
    have hh := mul_le_mul_right ((mul_le_mul_right hm δ).trans (show δ * S ≤ Y from le_add_self)) 7
    exact le_trans (le_of_eq (by ring)) hh
  rw [totalCost_eq hL hG hD hH]
  have hx : g₀ * X ≤ g₀ * Y := mul_le_mul_right le_self_add _
  have hh := add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_right (add_le_add hx (mul_le_mul_right (add_le_add ha hb) 2)) 2)
    (mul_le_mul_right (add_le_add ha hc) 2))
    (mul_le_mul_right (add_le_add (mul_le_mul_right hc 2) hd) 2)) (le_refl (h₀ * Y))) he
  exact hh.trans_eq (by ring)

end
end Bulk
end Curvature.Initial.ForcedStrip.FirstNormal
