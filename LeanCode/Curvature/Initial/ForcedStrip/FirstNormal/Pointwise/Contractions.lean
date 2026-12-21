import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Products

/-!
# Tangential trace and one-form estimates

Lemma 49.22 (`st:initial-angular:W-bounds`). The full derivatives of
θ and k are already controlled. Pair the differentiated one-form
against a single test vector, so its estimate has no frame factor.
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


theorem one_le {G : Mat 3} (hp : G.PosDef) {m : AmbientTensor 0 1} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ Z, |covOne m Z| ≤ b * length G Z) : Norms.length G m ≤ b := by
  let Z := (form G).inverse (covOne m)
  have he : form G Z = covOne m :=
    (RicciCoordinates.form_invertible hp.det_pos.ne').self_apply_inverse _
  have hn : Norms.length G m = length G Z := by
    refine (sq_eq_sq₀ (Norms.length_nonneg _ _) (Real.sqrt_nonneg _)).mp ?_
    rw [covOne_sq hp,← he,frame_sq hp]
    rfl
  rw [hn]
  rcases (show 0 ≤ length G Z from Real.sqrt_nonneg _).eq_or_lt with hz | hz
  · exact hz.symm.trans_le hb
  apply le_of_mul_le_mul_right _ hz
  rw [← sq,length_sq hp,he]
  exact (le_abs_self _).trans (h Z)

include H

theorem m_le (hx : x ∈ F.S w) :
    magnitude g (normalForm F g w T) x ≤ magnitude g θ x * vectorSize g W x := by
  have hp := H.ambient.data.positive x
  refine one_le hp (mul_nonneg (Norms.length_nonneg _ _) (Real.sqrt_nonneg _)) ?_
  intro Z
  rw [m_eq H d hx,abs_neg]
  exact covTwo_le hp _ _ _

theorem dm_le (hx : x ∈ F.S w) :
    F.tensorPLength g w (normalForm F g w T) x ≤
      2 * (F.tensorDLength g w θ x * vectorSize g W x +
        magnitude g θ x * F.vectorDLength g w W x) := by
  have hp := H.ambient.data.positive x
  have hb : 0 ≤ F.tensorDLength g w θ x * vectorSize g W x +
      magnitude g θ x * F.vectorDLength g w W x :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Norms.length_nonneg _ _) (Real.sqrt_nonneg _))
  refine sum_two hb (fun _ => Norms.length_nonneg _ _) fun i => one_le hp hb ?_
  intro Z
  rw [m_derivative H d hx,add_mul]
  refine (abs_sub ..).trans ?_
  rw [abs_neg]
  have h₁ := mul_le_mul_of_nonneg_right (tensor_leaf_le H hx θ i)
    (show 0 ≤ length (g x) (W x) from Real.sqrt_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left (vector_leaf_le H hx W i) (Norms.length_nonneg (g x) (θ x))
  exact add_le_add
    ((covTwo_le hp _ _ Z).trans (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _)))
    ((covTwo_le hp _ _ Z).trans (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)))

theorem dh_le (hx : x ∈ F.S w) :
    vectorSize g (F.dP g w (VectorTrace.trace g T)) x ≤
      2 * (vectorSize g (F.dP g w v₁) x + 2 *
        (Continuity.derivativeLength g k x * vectorSize g W x +
          magnitude g (kArray k) x *
            (F.vectorDLength g w N x * vectorSize g W x + F.vectorDLength g w W x))) := by
  have hp := H.ambient.data.positive x
  let b := vectorSize g (F.dP g w v₁) x + 2 *
    (F.tensorDLength g w (kArray k) x * vectorSize g W x +
      magnitude g (kArray k) x * (F.vectorDLength g w N x * vectorSize g W x +
        F.vectorDLength g w W x))
  have hb : 0 ≤ b := by
    unfold b vectorSize magnitude Norms.length length Phase.tensorDLength Phase.vectorDLength
    positivity
  have ht (i : Fin 2) : |fderivWithin ℝ (VectorTrace.trace g T) (F.S w) x (L x i)| ≤ b := by
    have h₀ := scalar_tangent_le H hx _ (F.frame_du w g H.inverse hx i) v₁
    rw [leaf_length H hx,mul_one] at h₀
    rw [h_derivative H d hx]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine add_le_add h₀ (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h₁ := covTwo_le hp (F.tensorD g w (kArray k) x (L x i)) (N x) (W x)
    have h₂ := covTwo_le hp (kArray k x) (F.vectorD g w N x (L x i)) (W x)
    have h₃ := covTwo_le hp (kArray k x) (N x) (F.vectorD g w W x (L x i))
    rw [normal_length H hx,mul_one] at h₁ h₃
    rw [mul_add (magnitude g (kArray k) x),← add_assoc,← mul_assoc]
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
    · exact h₁.trans (mul_le_mul_of_nonneg_right (tensor_leaf_le H hx _ i) (Real.sqrt_nonneg _))
    · exact h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (vector_leaf_le H hx _ i) (Norms.length_nonneg _ _)) (Real.sqrt_nonneg _))
    · exact h₃.trans (mul_le_mul_of_nonneg_left (vector_leaf_le H hx _ i) (Norms.length_nonneg _ _))
  have he := sum_two hb (fun i => abs_nonneg _) ht
  simp only [sq_abs,LapseMultipliers.tangential_sq H hx] at he
  rw [Real.sqrt_sq (show 0 ≤ length (g x) (F.dP g w (VectorTrace.trace g T) x)
    from Real.sqrt_nonneg _)] at he
  rw [derivativeLength_eq H hx]
  exact he

end Curvature.Initial.ForcedStrip.FirstNormal
