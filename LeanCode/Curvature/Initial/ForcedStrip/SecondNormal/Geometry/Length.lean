import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Closed
import Curvature.Initial.ForcedStrip.VectorTrace.Mixed.Tensor

/-!
# Recovering the second variation from tangential derivatives of Z

Lemma 49.26 (`st:initial-angular:Z-bounds`). The metric length of
an endomorphism is the Euclidean norm of its column lengths in a
metric orthonormal frame. Keep the two leaf columns and discard
the nonnegative normal contribution only for the endomorphism.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (frame length)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open FirstNormal (outer outer_apply outer_length closed_eq)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

open Continuity (invRoot)
open Norms (dual change)
open LapseMultipliers (vector vectorIndex vector_length length_sq)
open Sobolev (sum_coord_axis axis)

private def pairSlot : Fin 3 × Fin 3 ≃ Slot 1 1 where
  toFun i := (![i.1],![i.2])
  invFun I := (I.1 0,I.2 0)
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun i => by fin_cases i; rfl)
    (funext fun i => by fin_cases i; rfl)

private theorem component {G : Mat 3} (hp : G.PosDef) (A : AmbientTensor 1 1) (i j : Fin 3) :
    change (dual G) (invRoot G) A (pairSlot (i,j)) =
      change (dual G) (invRoot G) (vector (endo A (frame G j))) (vectorIndex.symm i) := by
  have he (k : Fin 3) : frame G j k = invRoot G j k := by
    have hs := Matrix.isHermitian_iff_isSymm.mp (Continuity.invRoot_pos hp).isHermitian
    change (Matrix.mulVec (invRoot G) (axis j).ofLp) k = _
    simpa [Matrix.mulVec,dotProduct,axis] using hs.apply j k
  rw [Norms.change_apply,← pairSlot.sum_comp,Fintype.sum_prod_type,Norms.change_apply,
    ← vectorIndex.symm.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : vector (endo A (frame G j)) (vectorIndex.symm b) =
      ∑ c, frame G j c * A (![b],![c]) := by
    change (∑ c, A (![b],![c]) * frame G j c) = _
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  rw [h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [he]
  simp [Norms.matrix_apply,pairSlot,vectorIndex,mul_assoc]

theorem endo_sq {G : Mat 3} (hp : G.PosDef) (A : AmbientTensor 1 1) :
    Norms.length G A ^ 2 = ∑ i, length G (endo A (frame G i)) ^ 2 := by
  simp only [← vector_length hp,Norms.length,EuclideanSpace.real_norm_sq_eq]
  rw [← pairSlot.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← vectorIndex.symm.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [component hp]

private theorem column_bound {t u v : Fin 2 → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (ha : a = √(∑ i, u i^2)) (hv : (∑ i, v i^2) ≤ b^2)
    (ht : ∀ i, 0 ≤ t i) (h : ∀ i, t i ≤ u i + v i) :
    (∑ i, t i^2) ≤ (a+b)^2 := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => pow_le_pow_left₀ (ht i) (h i) 2
  have h₂ : (∑ i, u i * v i) ≤ a * b := by
    rw [ha]
    exact (Real.sum_mul_le_sqrt_mul_sqrt ..).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hb,hv⟩) (Real.sqrt_nonneg _))
  have hu : ∑ i, u i ^ 2 = a ^ 2 := by rw [ha,Real.sq_sqrt (by positivity)]
  simp only [add_sq,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at h₁ ⊢
  exact h₁.trans (add_le_add (add_le_add hu.le
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))) hv)

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "v₂" => F.secondLapse w g d
local notation "D" => F.T₁ w g d
local notation "T" => F.T₂ w g d
local notation "θ" => F.thetaArray g w
local notation "α" => F.alpha g w
local notation "α₁" => F.δα w g d 1
local notation "α₂" => F.δα w g d 2
local notation "L" => F.leafFrame g w
local notation "m" => normalForm F g w T
local notation "β" => B F g w d

include H

theorem endo_leaf_sq (hx : x ∈ S) (A : AmbientTensor 1 1) :
    (∑ i, length (g x) (endo A (L x i))^2) ≤ Norms.length (g x) A ^ 2 := by
  have hp := H.ambient.data.positive x
  rw [endo_sq hp]
  have he := LapseMultipliers.split H hx ((form (g x)).bilinearComp (endo A) (endo A))
  simp_rw [length_sq hp]
  exact le_trans (le_add_of_nonneg_right
    (show 0 ≤ form (g x) (endo A (N x)) (endo A (N x)) from
      (length_sq hp _).symm ▸ sq_nonneg _)) he.ge

theorem T_le (hx : x ∈ S) :
    magnitude g T x ≤ F.vectorPLength g w Z x + magnitude g β x + magnitude g m x := by
  have hp := H.ambient.data.positive x
  have hd : 0 ≤ F.vectorPLength g w Z x := Real.sqrt_nonneg _
  have hb : 0 ≤ magnitude g β x := Norms.length_nonneg _ _
  have hm : 0 ≤ magnitude g m x := Norms.length_nonneg _ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [VectorTrace.Mixed.tensor_split H hx T]
  have he (i) : length (g x) (sharp (g x) (T x) (L x i)) ≤
      length (g x) (F.vectorD g w Z x (L x i)) + length (g x) (endo (β x) (L x i)) := by
    have hi := tangent_eq H d hx _ (F.frame_du w g H.inverse hx i)
    rw [eq_sub_of_add_eq hi.symm]
    exact FirstNormal.length_sub hp _ _
  have hc := column_bound hb (a := F.vectorPLength g w Z x)
    (u := fun i => length (g x) (F.vectorD g w Z x (L x i))) rfl
    (endo_leaf_sq H hx (β x)) (fun _ => Real.sqrt_nonneg _) he
  exact (add_le_add_left hc _).trans (by nlinarith only [mul_nonneg (add_nonneg hd hb) hm])

end Curvature.Initial.ForcedStrip.SecondNormal
