import Curvature.Optical.Massive.EnergySpace.Leaf

/-!
# Finite lists of parallel-frame tensors

A single operator bound holds on a real orthogonal sum with
arbitrary ranks, including the empty sum and the doubled indices
used to split complex tensors.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sharp.Euclidean (SliceGradient)
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)
open Heat.Parameter (Time)

variable {s C₀ h η K : ℝ} (F : Family C₀ h η s) {ι : Type*} [Fintype ι] (p q : ι → ℕ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def slots := ∑ a, (p a + q a)

def sumMatrix (L : Leaf K) (x : X) : Ambient p q →L[ℝ] Gradient 2 (Ambient p q) :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun i => WithLp.toLp 2 fun a =>
      matrix (p a+q a) L x (u a) i
    map_add' u v := PiLp.ext fun i => PiLp.ext fun a => by
      change matrix (p a+q a) L x (u a + v a) i = _
      rw [map_add]
      rfl
    map_smul' c u := PiLp.ext fun i => PiLp.ext fun a => by
      change matrix (p a+q a) L x (c • u a) i = _
      rw [map_smul]
      rfl }

theorem sumMatrix_apply (L : Leaf K) (x : X) (u : Ambient p q) (i : Fin 2) (a : ι) :
    sumMatrix p q L x u i a = matrix (p a+q a) L x (u a) i := rfl

theorem sumMatrix_continuous :
    ContinuousOn (fun z : Base => sumMatrix p q (F.leaf (clock F z.1)) z.2) (Strip s) := by
  refine continuousOn_clm_apply.mpr fun u => continuousOn_iff_continuous_restrict.mpr ?_
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
      (PiLp.continuous_apply 2 _ i).comp (continuousOn_iff_continuous_restrict.mp
        ((matrix_continuous F (p a+q a)).clm_apply (continuousOn_const (c := u a))))))

theorem sumMatrix_bound (L : Leaf K) (x : X) :
    ‖sumMatrix p q L x‖ ≤ scale K (slots p q) * L.length x := by
  have hn := L.length_nonneg x
  have hp : 0 ≤ scale K (slots p q) * L.length x := by unfold scale; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hp
  intro u
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  simp only [PiLp.norm_sq_eq_of_L2 _ (sumMatrix p q L x u _),sumMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← PiLp.norm_sq_eq_of_L2,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have he : p a + q a ≤ slots p q :=
    Finset.single_le_sum (f := fun b => p b + q b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact ((matrix _ L x).le_of_opNorm_le (matrix_bound _ L x) (u a)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold scale; gcongr) hn) (norm_nonneg _))

def listShift : Shift s (scale (4*C₀) (slots p q) * (4*C₀)) (Ambient p q) where
  B z := sumMatrix p q (F.leaf (clock F z.1)) z.2
  continuous := sumMatrix_continuous F p q
  four t ht := by
    let L := F.leaf (clock F t)
    rw [ENNReal.ofReal_mul (by unfold scale; positivity)]
    refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (g := L.length) (.of_forall fun x => ?_) 4) (mul_le_mul_right L.bound _)
    rw [Real.norm_of_nonneg (L.length_nonneg x)]
    exact sumMatrix_bound p q L x

theorem listShift_apply (t : Time s) (x : X) (u : Ambient p q) (i : Fin 2) (a : ι) :
    (listShift F p q).B (t,x) u i a = (F.leaf t).correction x (axis i) (u a) := by
  change sumMatrix p q (F.leaf (clock F t)) x u i a = _
  rw [clock_eq]
  rfl

end Curvature.Optical.Massive.EnergySpace
