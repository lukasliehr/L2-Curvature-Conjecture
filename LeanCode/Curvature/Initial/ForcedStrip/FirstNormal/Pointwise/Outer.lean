import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.First

/-!
# Norm of the rank-one term in the angular derivative

For Lemma 49.22 (`st:initial-angular:W-bounds`), transform the output
vector and the input covector in their own slots. The norm is exactly
the product of the two vector lengths.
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


open Continuity (invRoot)
open Norms (dual change)
open LapseMultipliers (vector vectorIndex vector_length)

def outer (G : Mat 3) (Y Z : Ambient) : AmbientTensor 1 1 :=
  endoArray ((form G Y).smulRight Z)

theorem outer_apply (G : Mat 3) (Y Z U : Ambient) :
    endo (outer G Y Z) U = form G Y U • Z := by
  rw [outer,endoArray_apply,ContinuousLinearMap.smulRight_apply]

private def pairSlot : Fin 3 × Fin 3 ≃ Slot 1 1 where
  toFun i := (![i.1],![i.2])
  invFun I := (I.1 0,I.2 0)
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun i => by fin_cases i; rfl)
    (funext fun i => by fin_cases i; rfl)

private theorem component {G : Mat 3} (hp : G.PosDef) (Y Z : Ambient) (i j : Fin 3) :
    change (dual G) (invRoot G) (outer G Y Z) (pairSlot (i,j)) =
      change (dual G) (invRoot G) (vector Z) (vectorIndex.symm i) *
        form G Y (frame G j) := by
  have he (k : Fin 3) : frame G j k = invRoot G j k := by
    have hs := Matrix.isHermitian_iff_isSymm.mp (Continuity.invRoot_pos hp).isHermitian
    change (Matrix.mulVec (invRoot G) (axis j).ofLp) k = _
    simpa [Matrix.mulVec,dotProduct,axis] using hs.apply j k
  rw [Norms.change_apply,← pairSlot.sum_comp,Fintype.sum_prod_type,Norms.change_apply,
    ← vectorIndex.symm.sum_comp,← sum_coord_axis (frame G j),map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : outer G Y Z (pairSlot (b,c)) = form G Y (axis c) * Z b := rfl
  rw [h,map_smul,he,smul_eq_mul]
  simp [Norms.matrix_apply,pairSlot,vectorIndex,vector]
  ring

theorem outer_length {G : Mat 3} (hp : G.PosDef) (Y Z : Ambient) :
    Norms.length G (outer G Y Z) = length G Z * length G Y := by
  refine (sq_eq_sq₀ (Norms.length_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))).mp ?_
  change Norms.length G (outer G Y Z) ^ 2 = (length G Z * length G Y) ^ 2
  rw [mul_pow,← vector_length hp Z,← frame_sq hp Y]
  simp only [Norms.length,EuclideanSpace.real_norm_sq_eq]
  rw [← pairSlot.sum_comp,Fintype.sum_prod_type,← vectorIndex.symm.sum_comp,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [component hp,mul_pow]

theorem tensor_triangle {r t : ℕ} (G : Mat 3) (A D : AmbientTensor r t) :
    Norms.length G (A+D) ≤ Norms.length G A + Norms.length G D := by
  change ‖toFrame G (A+D)‖ ≤ ‖toFrame G A‖ + ‖toFrame G D‖
  rw [map_add]
  exact norm_add_le ..

include H in
theorem B_le (hx : x ∈ F.S w) (ha : 1/2 ≤ a x) :
    magnitude g (B F g w d) x ≤ 2 * vectorSize g p x * vectorSize g W x := by
  change Norms.length (g x) (outer (g x) (W x) (α x)) ≤ _
  rw [outer_length (H.ambient.data.positive x)]
  exact mul_le_mul_of_nonneg_right (alpha_le H hx ha) (Real.sqrt_nonneg _)

end Curvature.Initial.ForcedStrip.FirstNormal
