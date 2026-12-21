import Curvature.Initial.ForcedStrip.FirstTheta.Slots.Normal
import Curvature.Initial.ForcedStrip.FirstTheta.Slots.Split

/-!
# All ambient slots in the first variation bound

Lemma 49.23 (`st:initial-angular:first-T`). Combine the four
tangent entries from the Riccati calculation with the normal row,
its transpose and the double normal entry. Recover the full ordered
square sum including the two tangential derivative directions.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize)
open LapseMultipliers (length_sq)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "L" => F.leafFrame g w
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


private theorem squares {B r u n : ℝ} (A : Fin 2 → Fin 2 → ℝ) (C : Fin 2 → ℝ)
    (hb : 0 ≤ B) (hu : 0 ≤ u) (hn : 0 ≤ n)
    (he : r ^ 2 = u ^ 2 + ((∑ i, ((∑ j, A i j ^ 2) + C i ^ 2)) + n ^ 2))
    (ht : ∀ i j, |A i j| ≤ 16 * B) (hc : ∀ i, |C i| ≤ B)
    (hu' : u ≤ B) (hn' : n ≤ B) :
    r ≤ 64 * B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [he]
  have hi (i : Fin 2) : (∑ j, A i j ^ 2) + C i ^ 2 ≤ 2 * (16 * B) ^ 2 + B ^ 2 := by
    refine add_le_add ?_ ?_
    · have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        pow_le_pow_left₀ (abs_nonneg _) (ht i j) 2
      simpa only [sq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_ofNat] using h
    · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
  refine (add_le_add (pow_le_pow_left₀ hu hu' 2) (add_le_add
    (Finset.sum_le_sum fun i _ => hi i) (pow_le_pow_left₀ hn hn' 2))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith only [sq_nonneg B]

include H

theorem derivative_of_tangent (hx : x ∈ F.S w)
    (ht : ∀ i j, |covTwo (F.tensorN g w T x) (L x i) (L x j)| ≤
      16 * tangentCost F g w d x) :
    F.tensorDLength g w T x ≤ 64 * majorant F g w d x := by
  let A := F.tensorN g w T x
  let Z := sharp (g x) A (N x)
  let B := majorant F g w d x
  have hp := H.ambient.data.positive x
  have hu : 0 ≤ F.tensorPLength g w T x := Real.sqrt_nonneg _
  have hb := tangentCost_nonneg F g w d x
  have h₁ : 0 ≤ magnitude g θ x * F.vectorDLength g w W x :=
    mul_nonneg (Norms.length_nonneg _ _) (Real.sqrt_nonneg _)
  have h₂ : 0 ≤ magnitude g T x * F.vectorDLength g w N x :=
    mul_nonneg (Norms.length_nonneg _ _) (Real.sqrt_nonneg _)
  have hB : tangentCost F g w d x ≤ B := by unfold B majorant; linarith only [hu,h₁,h₂]
  have hU : F.tensorPLength g w T x ≤ B := by unfold B majorant; linarith only [hb,h₁,h₂]
  have hn : length (g x) Z ≤ B := by
    refine (normal_slot_le H d hx).trans ?_
    exact add_le_add (add_le_add ((tangentCost_lower F g w d x).trans
      (le_add_of_nonneg_left hu)) le_rfl) le_rfl
  have hc (i) : |covTwo A (L x i) (N x)| ≤ B := by
    have he := form_le hp Z (L x i)
    rw [leaf_length H hx,mul_one] at he
    unfold Z A at he
    rw [sharp_pair hp,normal_symm H d hx] at he
    exact he.trans hn
  have he := derivative_sq H hx T
  rw [tensor_sq H hx] at he
  exact squares (fun i j => covTwo A (L x i) (L x j)) (fun i => covTwo A (L x i) (N x))
    (majorant_nonneg F g w d x) hu (show 0 ≤ length (g x) Z from Real.sqrt_nonneg _)
    he (fun i j => (ht i j).trans (mul_le_mul_of_nonneg_left hB (by norm_num))) hc hU hn

end Curvature.Initial.ForcedStrip.FirstTheta
