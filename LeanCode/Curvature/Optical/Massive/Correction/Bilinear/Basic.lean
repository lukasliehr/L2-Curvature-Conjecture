import Curvature.Optical.Massive.Correction.Bilinear.Read
import Curvature.Optical.Massive.Correction.Lambda

/-!
# Fixed real bilinear maps for the mixed error

The real two-tensor acts on the first derivative slot. Applying
the signed rotation after this action, or multiplying it by the
trace, gives the two maps on the full differentiated list. This
construction fixes their values on every simple tensor.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction.Bilinear

open Sharp (X)
open Sobolev (Gradient axis)

set_option maxHeartbeats 450000

def trace : Two →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun A := ∑ i, A ![i,i]
    map_add' _ _ := Finset.sum_add_distrib
    map_smul' _ _ := (Finset.mul_sum _ _ _).symm }

theorem trace_apply (A : Two) : trace A = ∑ i, A ![i,i] := rfl

section Action

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private def rows (A : Two) : Gradient 2 W →L[ℝ] Gradient 2 W :=
  LinearMap.toContinuousLinearMap {
    toFun Y := WithLp.toLp 2 fun i => ∑ j, A ![i,j] • Y j
    map_add' Y Z := PiLp.ext fun i => by
      change ∑ j, A ![i,j] • (Y+Z) j = _
      simp only [PiLp.add_apply,smul_add,Finset.sum_add_distrib]
    map_smul' c Y := PiLp.ext fun i => by
      change ∑ j, A ![i,j] • (c • Y) j = _
      simp only [PiLp.smul_apply,Finset.smul_sum,smul_comm _ c,RingHom.id_apply] }

def act : Two →L[ℝ] Gradient 2 W →L[ℝ] Gradient 2 W :=
  LinearMap.toContinuousLinearMap {
    toFun := rows W
    map_add' A B := ContinuousLinearMap.ext fun Y => PiLp.ext fun i => by
      change ∑ j, (A+B) ![i,j] • Y j = (∑ j, A ![i,j] • Y j) + ∑ j, B ![i,j] • Y j
      simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' c A := ContinuousLinearMap.ext fun Y => PiLp.ext fun i => by
      change ∑ j, (c • A) ![i,j] • Y j = c • ∑ j, A ![i,j] • Y j
      simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum] }

variable {W}

theorem act_apply (A : Two) (Y : Gradient 2 W) (i : Fin 2) :
    act W A Y i = ∑ j, A ![i,j] • Y j := rfl

end Action

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (D : Block W)

attribute [local instance] InnerProductSpace.complexToReal

def T₁ : Two →L[ℝ] Gradient 2 W →L[ℝ] Gradient 2 W :=
  ((ContinuousLinearMap.compL ℝ _ _ _) ((Λ D).restrictScalars ℝ)).comp (act W)

def T₂ : Two →L[ℝ] Gradient 2 W →L[ℝ] Gradient 2 W :=
  trace.smulRight ((Λ D).restrictScalars ℝ)

def twist : X →L[ℝ] W →L[ℝ] Gradient 2 W :=
  ((ContinuousLinearMap.compL ℝ _ _ _) ((Λ D).restrictScalars ℝ)).comp FaceTraces.tensorPoint.flip

def twistList : One →L[ℝ] W →L[ℝ] Gradient 2 W := (twist D).comp read

theorem twist_apply (z : X) (v : W) : twist D z v = b D z v := rfl

theorem twistList_apply (q : One) (v : W) : twistList D q v = b D (read q) v := rfl

theorem T₁_apply (A : Two) (Y : Gradient 2 W) : T₁ D A Y = Λ D (act W A Y) := rfl

theorem T₂_apply (A : Two) (Y : Gradient 2 W) : T₂ D A Y = trace A • Λ D Y := rfl

theorem act_insert (A : Two) (z : X) (v : W) :
    act W A (Block.insert z v) = Block.insert (act ℝ A z) v := by
  refine PiLp.ext fun i => ?_
  rw [act_apply,Block.insert_apply,act_apply,Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => (mul_smul (A ![i,j]) (z j) v).symm

theorem T₁_insert (A : Two) (z : X) (v : W) :
    T₁ D A (Block.insert z v) = b D (act ℝ A z) v := by
  rw [T₁_apply,act_insert]
  rfl

theorem T₂_insert (A : Two) (z : X) (v : W) :
    T₂ D A (Block.insert z v) = trace A • b D z v := rfl

theorem decompose (Y : Gradient 2 W) :
    Y = ∑ i, Block.insert (axis i) (Y i) := by
  refine PiLp.ext fun j => ?_
  fin_cases j <;> simp [Fin.sum_univ_two,Block.insert_axis]

theorem T₁_rows (A : Two) (Y : Gradient 2 W) :
    T₁ D A Y = ∑ i, b D (act ℝ A (axis i)) (Y i) := by
  conv_lhs => rw [decompose Y,map_sum]
  exact Finset.sum_congr rfl fun i _ => T₁_insert D A _ _

theorem T₂_rows (A : Two) (Y : Gradient 2 W) :
    T₂ D A Y = ∑ i, trace A • b D (axis i) (Y i) := by
  conv_lhs => rw [decompose Y,map_sum]
  exact Finset.sum_congr rfl fun i _ => T₂_insert D A _ _

end Curvature.Optical.Massive.Correction.Bilinear
