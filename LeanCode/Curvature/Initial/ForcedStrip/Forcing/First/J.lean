import Curvature.Initial.ForcedStrip.Forcing.First.Strong
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Products

/-!
# Strong bound on J

Lemma `st:initial-angular:r-forcing`. The two normal arguments
in k(N,N) contribute one factor of the derivative of N apiece.
All derivative terms in J are tested against the actual tangent W.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing.First
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times frame length dV ricciLength)
open Norms (timeMeasure timeLp leafH mixedH leafLp stripLp mixedLp magnitude stripSup)
open FirstNormal.Bulk (Estimate W_continuous p_continuous k_four dN_four full_tensor regular_k)
open VectorTrace (covTwo)
open VectorTrace.Elliptic (covTwo_theta)
open VectorTrace.Elliptic (leaf_length normal_length covTwo_le linear_le form_le)
open FirstNormal (vector_direction_le tensor_direction_le)
open Low (vectorSize kArray)
set_option maxHeartbeats 610000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hs : CL*ε ≤ 1/2) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "G" => F.gradScalar g w a
local notation "p" => F.dP g w a
local notation "v" => F.v w g d
local notation "q" => F.q g w
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "E" => F.laplaceP g w a
local notation "A" => ENNReal.ofReal (CL*ε)
local notation "C" => ENNReal.ofReal CL
local notation "M" => F.M₁ w g d
local notation "Z" => F.A₁ w g d
local notation "Y" => F.firstThetaSize w g d
local notation "B" => (M + Z + Y)
local notation "δ" => ENNReal.ofReal ε

include H

theorem ricci_le (x u z : Ambient) :
    |Chart.ricci (field g) x u z| ≤ ricciLength g x * length (g x) u * length (g x) z := by
  let R := Chart.ricci (field g) x
  have hp := H.ambient.data.positive x
  have he : (∑ i, R.flip z (frame (g x) i) ^ 2) ≤ (ricciLength g x * length (g x) z)^2 := by
    rw [mul_pow,ricciLength,Continuity.norm₂,Real.sq_sqrt (by positivity),Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := pow_le_pow_left₀ (abs_nonneg _) (linear_le hp (R (frame (g x) i)) z) 2
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)] at hi
    exact hi
  exact (linear_le hp (R.flip z) u).trans ((mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),he⟩)
    (Real.sqrt_nonneg _)).trans_eq (mul_right_comm _ _ _))

theorem dK_le (hx : x ∈ F.S w) (u : Ambient) :
    |fderivWithin ℝ (F.kNN g k w) (F.S w) x u| ≤
      (F.tensorDLength g w (kArray k) x +
        2 * (magnitude g (kArray k) x * F.vectorDLength g w N x)) * length (g x) u := by
  have hp := H.ambient.data.positive x
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hh := FirstNormal.covTwo_product (regular_k H w) hn hn hx g u
  change fderivWithin ℝ (F.kNN g k w) (F.S w) x u = _ at hh
  rw [hh]
  have h₁ := covTwo_le hp (F.tensorD g w (kArray k) x u) (N x) (N x)
  have h₂ := covTwo_le hp (kArray k x) (F.vectorD g w N x u) (N x)
  have h₃ := covTwo_le hp (kArray k x) (N x) (F.vectorD g w N x u)
  simp only [normal_length H hx,mul_one] at h₁ h₂ h₃
  have he := mul_le_mul_of_nonneg_left (vector_direction_le H w N x u)
    (Norms.length_nonneg (g x) (kArray k x))
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add
    (h₁.trans (tensor_direction_le H w (kArray k) x u)) (h₂.trans he))) (h₃.trans he)).trans_eq ?_)
  unfold magnitude
  ring

theorem combined_le (hx : x ∈ F.S w) (u z : Ambient) :
    |combined F g k w x u z| ≤
      (F.tensorDLength g w (kArray k) x + ricciLength g x) * length (g x) u * length (g x) z := by
  have hd := tensor_direction_le H w (kArray k) x (N x)
  rw [normal_length H hx,mul_one] at hd
  rw [combined,add_apply,add_apply,add_mul,add_mul]
  exact (abs_add_le ..).trans (add_le_add ((covTwo_le (H.ambient.data.positive x) _ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))) (ricci_le H x u z))

theorem dk_two (w : Sphere) : Estimate F g w 2 (F.tensorDLength g w (kArray k)) A :=
  ⟨full_tensor H (regular_k H w),FirstNormal.dk_le H w⟩

theorem dq_two (w : Sphere) : Estimate F g w 2 (vectorSize g (F.dP g w (F.q g w))) A :=
  ⟨LapseMultipliers.dPq_continuous H,(LapseMultipliers.low H w).2.2.2.1⟩

include hs

theorem J_point (hx : x ∈ F.S w) :
    |J F g k w d x| ≤
      (4 * vectorSize g (F.dP g w q) x +
        (F.tensorDLength g w (kArray k) x + 2 * (magnitude g (kArray k) x * F.vectorDLength g w N x)) +
        2 * (F.tensorDLength g w (kArray k) x + ricciLength g x)) * vectorSize g W x := by
  have hi := LapseMultipliers.inv_bound H w hs hx
  have hq := VectorTrace.Elliptic.scalar_tangent_le H hx (W x) (FirstNormal.W_tangent H d hx) q
  have hu := combined_le H hx (N x) (W x)
  rw [normal_length H hx,mul_one] at hu
  rw [J,add_mul,add_mul]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add ?_ (dK_le H hx _))) ?_)
  · rw [abs_mul,abs_mul,abs_neg,abs_of_pos hi.1,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc (4:ℝ)]
    exact mul_le_mul (by linarith [hi.2]) hq (abs_nonneg _) (by norm_num)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

theorem J_two : Estimate F g w 2 (J F g k w d) (11 * A * M) := by
  have ht : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hd := (dk_two H w).add (((k_four H w).product (dN_four H w)).scale 2) ht
  have hc := ((dk_two H w).add (FirstTheta.Bounds.ricci H w) ht).scale 2
  have he := ((((dq_two H w).scale 4).add hd ht).add hc ht).right (W_continuous H d)
  norm_num only [Nat.cast_ofNat] at he
  refine ⟨(J_smooth H d).continuousOn,(compare he (fun _ hx => J_point H hs d hx)).trans ?_⟩
  have hA : A ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  refine mul_le_mul_left ?_ _
  have hh : A*A ≤ A := mul_le_of_le_one_left zero_le hA
  exact (add_le_add_left (add_le_add_right (add_le_add_right
    (mul_le_mul_right hh 2) _) _) _).trans_eq (by ring)

end Curvature.Initial.ForcedStrip.Forcing.First
