import Curvature.Initial.ForcedStrip.Forcing.JointEstimate.Remainder
import Curvature.Initial.ForcedStrip.Forcing.ProductEstimate.Sup

/-!
# Grouping the regular products in the differentiated source

Lemma 49.16 (`st:initial-angular:r-forcing`). The factor containing
W has a uniform second norm on the leaves. Its companion contains
only background fields measured in the bulk second norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame length dV times ricciLength)
open Low (vectorSize kArray)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp magnitude leafH mixedH stripLp
  stripSup componentsH components mixedComponents)
open Phase (coordinate)
open FirstNormal.Bulk (Estimate W_continuous)
open VectorTrace.Elliptic (normal_length form_le linear_le)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {s : ℝ} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

namespace JointEstimate

def angularFactor (F : Phase) (g k : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  ProductEstimate.low F g k w x * vectorSize g (F.W w g d) x +
    F.vectorDLength g w (F.W w g d) x

def spatialFactor (F : Phase) (g k : Field) (w : Sphere) (x : Ambient) :=
  vectorSize g (F.dP g w (F.q g w)) x + kGradient F g k w x +
    F.tensorDLength g w (kArray k) x + ricciLength g x

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "q" => F.q g w
local notation "Q" => F.nScalar g w (F.q g w)
local notation "p" => F.dP g w (F.a g w)
local notation "K" => F.kNN g k w
local notation "Y" => bracket F g w d
local notation "θ" => F.thetaArray g w
local notation "C" => ENNReal.ofReal CL
local notation "A" => ENNReal.ofReal (CL*ε)
local notation "δ" => ENNReal.ofReal ε
local notation "M" => F.M₁ w g d
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "D" => ENNReal.ofReal (FirstNormal.derivativeCost CL)

local notation "dq" => vectorSize g (F.dP g w q)
local notation "dk" => F.tensorDLength g w (kArray k)
local notation "dW" => F.vectorDLength g w W
local notation "w₀" => vectorSize g W
local notation "G" => kGradient F g k w
local notation "R" => remainder F g k w d
local notation "L" => ProductEstimate.low F g k w
local notation "U" => angularFactor F g k w d
local notation "V" => spatialFactor F g k w
local notation "E₀" => etaFlux F g k w d

local notation "α" => vectorSize g (F.alpha g w)
local notation "R₀" => ricciLength g

theorem low_nonneg (F : Phase) (g k : Field) (w : Sphere) (x : Ambient) :
    0 ≤ ProductEstimate.low F g k w x :=
  add_nonneg (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    (Norms.length_nonneg _ _)) (Norms.length_nonneg _ _)

theorem angular_nonneg (F : Phase) (g k : Field) (d : Direction w) (x : Ambient) :
    0 ≤ angularFactor F g k w d x :=
  add_nonneg (mul_nonneg (low_nonneg _ _ _ _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem kGradient_nonneg (F : Phase) (g k : Field) (w : Sphere) (x : Ambient) :
    0 ≤ kGradient F g k w x := add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg (Norms.length_nonneg _ _) (Real.sqrt_nonneg _)))

theorem spatial_nonneg (F : Phase) (g k : Field) (w : Sphere) (x : Ambient) :
    0 ≤ spatialFactor F g k w x := add_nonneg (add_nonneg
      (add_nonneg (Real.sqrt_nonneg _) (kGradient_nonneg _ _ _ _ _)) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)

theorem factor_bounds (F : Phase) (g k : Field) (d : Direction w) (x : Ambient) :
    let l := ProductEstimate.low F g k w x
    let u := angularFactor F g k w d x
    let z := spatialFactor F g k w x
    |F.q g w x| ≤ l ∧
    l * vectorSize g (F.W w g d) x ≤ u ∧ F.vectorDLength g w (F.W w g d) x ≤ u ∧
    vectorSize g (F.dP g w (F.q g w)) x ≤ z ∧ kGradient F g k w x ≤ z ∧
    F.tensorDLength g w (kArray k) x + ricciLength g x ≤ z := by
  have ht := Norms.length_nonneg (g x) (F.thetaArray g w x)
  have hk := Norms.length_nonneg (g x) (kArray k x)
  have hp : 0 ≤ vectorSize g (F.dP g w (F.a g w)) x := Real.sqrt_nonneg _
  have hn := low_nonneg F g k w x
  have hw : 0 ≤ vectorSize g (F.W w g d) x := Real.sqrt_nonneg _
  have hd : 0 ≤ F.vectorDLength g w (F.W w g d) x := Real.sqrt_nonneg _
  have hh : 0 ≤ vectorSize g (F.dP g w (F.q g w)) x := Real.sqrt_nonneg _
  have hv := kGradient_nonneg F g k w x
  have he : 0 ≤ F.tensorDLength g w (kArray k) x := Real.sqrt_nonneg _
  have hr : 0 ≤ ricciLength g x := Real.sqrt_nonneg _
  dsimp only [angularFactor,spatialFactor]
  refine ⟨?_,le_add_of_nonneg_right hd,le_add_of_nonneg_left (mul_nonneg hn hw),?_,?_,?_⟩
  · unfold ProductEstimate.low magnitude
    linarith
  all_goals linarith

include H

theorem bracket_le (hx : x ∈ S) : vectorSize g Y x ≤ U x := by
  have hn := FirstNormal.vector_direction_le H w W x (N x)
  rw [normal_length H hx,mul_one] at hn
  have hs := VectorTrace.Elliptic.shape_le (w := w) H x (W x)
  have hb : magnitude g θ x ≤ L x := by
    unfold ProductEstimate.low
    exact (le_add_of_nonneg_left (add_nonneg (show 0 ≤ vectorSize g p x from Real.sqrt_nonneg _)
      (abs_nonneg _))).trans (le_add_of_nonneg_right (Norms.length_nonneg _ _))
  rw [angularFactor,add_comm]
  exact (FirstNormal.length_sub (H.ambient.data.positive x) _ _).trans (add_le_add hn
    (hs.trans (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))))

theorem divW_le (hx : x ∈ S) :
    |F.divP g w W x| ≤ 2 * dW x := by
  have he (i : Fin 2) :
      |form (g x) (F.vectorD g w W x (F.leafFrame g w x i)) (F.leafFrame g w x i)| ≤ dW x := by
    have hh := form_le (H.ambient.data.positive x)
      (F.vectorD g w W x (F.leafFrame g w x i)) (F.leafFrame g w x i)
    rw [VectorTrace.Elliptic.leaf_length H hx,mul_one] at hh
    exact hh.trans (FirstNormal.vector_leaf_le H hx W i)
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (s := Finset.univ) fun i _ => he i).trans_eq (by simp))

include hsmall

theorem combined_coefficients (hx : x ∈ S) :
    magnitude g θ x + α x + magnitude g (kArray k) x ≤ 2 * L x ∧
    magnitude g (kArray k) x ≤ 2 * L x ∧ 3 * magnitude g θ x + α x ≤ 3 * L x := by
  have ha := FirstNormal.alpha_le H hx (Volume.half H w hsmall x hx)
  have ht : 0 ≤ magnitude g θ x := Norms.length_nonneg _ _
  have hk : 0 ≤ magnitude g (kArray k) x := Norms.length_nonneg _ _
  have hp : 0 ≤ vectorSize g p x := Real.sqrt_nonneg _
  have hq := abs_nonneg (q x)
  unfold vectorSize at ha hp ⊢
  unfold ProductEstimate.low vectorSize
  constructor
  · linarith only [ha,ht,hk,hp,hq]
  constructor <;> linarith only [ha,ht,hk,hp,hq]

theorem residual_le (hx : x ∈ S) : |jointResidual F g k w x (W x)| ≤ 648 * (U x * V x) := by
  obtain ⟨ht,hk,_⟩ := combined_coefficients H hsmall (w := w) hx
  obtain ⟨_,hu,_,_,_,hv⟩ := factor_bounds F g k d x
  have hb := add_le_add (mul_le_mul_of_nonneg_right ht (show 0 ≤ dk x from Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right hk (show 0 ≤ R₀ x from Real.sqrt_nonneg _))
  rw [← mul_add] at hb
  refine (Joint.residual_closed H d hx).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (by norm_num : (0:ℝ) ≤ 324)) (show 0 ≤ w₀ x from Real.sqrt_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul hu hv (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (angular_nonneg ..)) (by norm_num : (0:ℝ) ≤ 648))
  ring

theorem correction_le (hx : x ∈ S) : |jointCorrection F g k w d x| ≤ 3 * (U x * V x) := by
  obtain ⟨_,_,ht⟩ := combined_coefficients H hsmall (w := w) hx
  have hw := mul_le_mul_of_nonneg_right ht (show 0 ≤ w₀ x from Real.sqrt_nonneg _)
  have hh : (3 * magnitude g θ x + α x) * w₀ x + 3 * dW x ≤ 3 * U x := by
    rw [angularFactor,mul_add,← mul_assoc]
    exact add_le_add hw le_rfl
  have hv := (factor_bounds F g k d x).2.2.2.2.2
  refine (Joint.correction_le H d hx).trans ?_
  rw [mul_comm (dk x + R₀ x)]
  exact (mul_le_mul hh hv (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num) (angular_nonneg ..))).trans_eq (mul_assoc ..)

end JointEstimate
end Curvature.Initial.ForcedStrip.Forcing
