import Curvature.Optical.Massive.FaceTraces.Data
import Curvature.Optical.Massive.Slice.Transfer
import Curvature.Optical.Massive.Graph.Perturbation.ZeroOrder
import Curvature.Optical.Massive.EnergySpace.Map
import Curvature.Measure.Holder

/-!
# Multiplication by a real covector in the transported component spaces

For `st:fd110-1:face-traces` the real covector enters the product
through its half-order trace. The product is complex-linear in the
block field and depends continuously on the covector in operator norm.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X Cutoff hSize)
open Sobolev (L2Class Hs Gradient HasWeakGradient)
open Slice (half)
open Sharp.PlaneSobolev (C C_pos real_four)
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def quarticCost := (C (1/2))^2

theorem quarticCost_pos : 0 < quarticCost := pow_pos (C_pos half) _

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W]

omit [CompleteSpace W] in
theorem insert_norm (x : X) (v : W) : ‖Block.insert x v‖ = ‖x‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Sobolev.gradient_norm_sq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [Block.insert_apply,norm_smul,mul_pow]

omit [CompleteSpace W] in
theorem insert_add (x y : X) (v : W) :
    Block.insert (x+y) v = Block.insert x v + Block.insert y v :=
  PiLp.ext fun i => add_smul (x i) (y i) v

section Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def simple (v : E) (x : X) : G E := WithLp.toLp 2 fun i => x i • v

theorem simple_norm (v : E) (x : X) : ‖simple v x‖ = ‖x‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Sobolev.gradient_norm_sq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    change ‖x i • v‖ ^ 2 = _
    rw [norm_smul,mul_pow]

def tensorPoint : E →L[ℝ] X →L[ℝ] G E :=
  let B : E →ₗ[ℝ] X →ₗ[ℝ] G E := LinearMap.mk₂ ℝ simple
    (fun v w x => PiLp.ext fun i => smul_add (x i) v w)
    (fun a v x => PiLp.ext fun i => smul_comm (x i) a v)
    (fun v x y => PiLp.ext fun i => add_smul (x i) (y i) v)
    (fun a v x => PiLp.ext fun i => mul_smul a (x i) v)
  B.mkContinuous₂ 1 fun v x => by
    change ‖simple v x‖ ≤ _
    rw [simple_norm,one_mul,mul_comm]

end Real

def pair (z : Z) (v : V W) (x : X) :=
  Block.insert (value z x) (Hs.physical zero_le_one v x)

theorem pair_estimate (z : Z) (v : V W) :
    MemLp (pair z v) 2 volume ∧
    eLpNorm (pair z v) 2 volume ≤ ENNReal.ofReal (quarticCost * ‖z‖ * ‖v‖) := by
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hc := C_pos half
  have he : eLpNorm (pair z v) 2 volume ≤ ENNReal.ofReal (quarticCost * ‖z‖ * ‖v‖) := by
    refine le_trans (eLpNorm_le_mul_of_ae_le_mul (p := 4) (q := 4)
      (Lp.aestronglyMeasurable (value z)) (Lp.aestronglyMeasurable (Hs.physical zero_le_one v))
      zero_le_one (.of_forall fun x => ?_)) ?_
    · rw [one_mul]
      exact (insert_norm _ _).le
    rw [ENNReal.ofReal_one,one_mul]
    refine (mul_le_mul' (real_four z) (Graph.Perturbation.four half.2.le v)).trans_eq ?_
    rw [quarticCost,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow hc.le,ofReal_norm,ofReal_norm,sq]
    ac_rfl
  exact ⟨⟨tensorPoint.aestronglyMeasurable_comp₂
    (Lp.aestronglyMeasurable (Hs.physical zero_le_one v)) (Lp.aestronglyMeasurable (value z)),
    he.trans_lt ENNReal.ofReal_lt_top⟩,he⟩

def tensorLinear (z : Z) : V W →ₗ[ℂ] H (G W) where
  toFun v := (pair_estimate z v).1.toLp _
  map_add' v w := by
    apply Lp.ext
    refine (pair_estimate z _).1.coeFn_toLp.trans
      (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [(pair_estimate z v).1.coeFn_toLp,(pair_estimate z w).1.coeFn_toLp,
      Lp.coeFn_add (Hs.physical zero_le_one v) (Hs.physical zero_le_one w)] with x hv hw hx
    rw [Pi.add_apply,hv,hw,pair,map_add,hx,Pi.add_apply,map_add]
    rfl
  map_smul' c v := by
    apply Lp.ext
    refine (pair_estimate z _).1.coeFn_toLp.trans
      (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
    filter_upwards [(pair_estimate z v).1.coeFn_toLp,
      Lp.coeFn_smul c (Hs.physical zero_le_one v)] with x hv hx
    rw [Pi.smul_apply,hv,pair,map_smul,hx,Pi.smul_apply,map_smul]
    rfl

theorem tensor_bound (z : Z) (v : V W) :
    ‖tensorLinear z v‖ ≤ quarticCost * ‖z‖ * ‖v‖ := by
  change ‖(pair_estimate z v).1.toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  have := quarticCost_pos
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (pair_estimate z v).2

def tensor (z : Z) : V W →L[ℂ] H (G W) :=
  (tensorLinear z).mkContinuous _ (tensor_bound z)

theorem tensor_ae (z : Z) (v : V W) : ⇑(tensor z v) =ᵐ[volume] pair z v :=
  (pair_estimate z v).1.coeFn_toLp

theorem tensor_norm (z : Z) : ‖tensor (W := W) z‖ ≤ quarticCost * ‖z‖ :=
  (tensor (W := W) z).opNorm_le_bound (mul_nonneg quarticCost_pos.le (norm_nonneg _)) (tensor_bound z)

theorem tensor_add (z y : Z) : tensor (W := W) (z+y) = tensor z + tensor y := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  rw [add_apply]
  refine (tensor_ae _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [tensor_ae z v,tensor_ae y v,Lp.coeFn_add (value z) (value y)] with x hz hy hx
  rw [Pi.add_apply,hz,hy,pair,map_add,hx,Pi.add_apply,insert_add]
  rfl

theorem tensor_continuous : Continuous (tensor (W := W)) := by
  suffices LipschitzWith quarticCost.toNNReal (tensor (W := W)) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun z y => ?_
  have he := tensor_add (W := W) (z-y) y
  rw [sub_add_cancel] at he
  rw [dist_eq_norm,dist_eq_norm,← eq_sub_of_add_eq he.symm,Real.coe_toNNReal _ quarticCost_pos.le]
  exact tensor_norm (W := W) _

end Curvature.Optical.Massive.FaceTraces
