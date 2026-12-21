import Curvature.Hilbert.Commuted.Field
import Curvature.Hilbert.CovariantProducts.Lift
import Curvature.DivCurl.Notation.Geometry

/-!
# Universal fibre bounds

On an orthonormal frame each trace costs at most √3. The tensor
product factors the sum of squares and each slot permutation
preserves that sum. These estimates concern arbitrary fibre
arguments, independently of tensor field regularity.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Hilbert.Commuted
open Tensor Tensor.WeightedContractions
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {r s t u : ℕ} {p : M}
local notation "b" => Initial.basis
local notation "Rg" => Tensor.RegularOn b ∞
local notation "D" => Tensor.covariantDerivative b hg.toSmoothMetric

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] tangent
open DivCurl (Frame frame_nonempty arrayNorm arrayNorm_product arrayNorm_reindex
  arrayNorm_trace arrayNorm_add)
open scoped Real

abbrev labels (s : ℕ) := Fin s → Spatial

def lowerArray (e : Frame hg p) (T : Tensor (TangentSpace I p) 0 s) (J : labels s) :=
  components e.val 0 s T (Fin.elim0,J)

theorem norm_array (e : Frame hg p) (T : Tensor (TangentSpace I p) 0 s) :
    hg.tensorNorm T = arrayNorm (lowerArray hg e T) := by
  change metricNorm (hg.flat p) T = _
  rw [DivCurl.tensorNorm_eq_arrayNorm («b» := e.val) (L := hg.flat p) (fun i j => e.property i j),
    arrayNorm,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
  rfl

theorem norm_product (P : Tensor (TangentSpace I p) 0 r) (Q : Tensor (TangentSpace I p) 0 s) :
    hg.tensorNorm (product P Q) = hg.tensorNorm P * hg.tensorNorm Q := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
  rw [norm_array hg e,norm_array hg e P,norm_array hg e Q,
    ← arrayNorm_reindex (Fin.appendEquiv r s) (lowerArray hg e (product P Q)),
    ← arrayNorm_product]
  exact congrArg arrayNorm (funext fun ij => Op.tensor_components e.val P Q ij.1 ij.2)

theorem norm_permute (f : Fin s ≃ Fin t) (T : Tensor (TangentSpace I p) 0 s) :
    hg.tensorNorm (permute f.symm T) = hg.tensorNorm T := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
  rw [norm_array hg e,norm_array hg e T,← arrayNorm_reindex
    (Equiv.arrowCongr f.symm (Equiv.refl Spatial)) (lowerArray hg e T)]
  refine congrArg arrayNorm (funext fun J => ?_)
  rw [lowerArray,permute_components,Equiv.symm_symm]
  rfl

def traceOrder (s : ℕ) : (labels s × Spatial × Spatial) ≃ labels (s+2) where
  toFun j := Fin.cons j.2.1 (Fin.cons j.2.2 j.1)
  invFun J := (Fin.tail (Fin.tail J),J 0,Fin.tail J 0)
  left_inv j := by simp
  right_inv J := by simp

theorem norm_trace (T : Tensor (TangentSpace I p) 0 (s+2)) :
    hg.tensorNorm (tracePair (hg.flat p) T) ≤ √3 * hg.tensorNorm T := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
  have he : Matrix.of (fun i j => hg.flat p (e.val i) (e.val j)) = 1 := by
    ext i j
    rw [Matrix.of_apply,Matrix.one_apply]
    exact e.property _ _
  rw [norm_array hg e,norm_array hg e T,← arrayNorm_reindex (traceOrder s) (lowerArray hg e T)]
  refine le_trans (le_of_eq (congrArg arrayNorm (funext fun J => ?_))) (arrayNorm_trace _ (by simp))
  rw [lowerArray,tracePair_components _ e.val (hg.symm p),he,inv_one]
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

theorem norm_add (P Q : Tensor (TangentSpace I p) 0 s) :
    hg.tensorNorm (P+Q) ≤ hg.tensorNorm P + hg.tensorNorm Q := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
  rw [norm_array hg e,norm_array hg e P,norm_array hg e Q]
  exact (le_of_eq (congrArg arrayNorm (funext fun _ => by
    simp [lowerArray]))).trans (arrayNorm_add _ _)

theorem norm_neg (P : Tensor (TangentSpace I p) 0 s) :
    hg.tensorNorm (-P) = hg.tensorNorm P := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
  rw [norm_array hg e,norm_array hg e P]
  simp [arrayNorm,lowerArray]

namespace Op

def cost : {t : ℕ} → Op r s t → ℝ
  | _, .tensor => 1
  | _, .perm a _ => a.cost
  | _, .trace a => √3 * a.cost

theorem cost_nonneg (a : Op r s t) : 0 ≤ a.cost := by
  induction a with
  | tensor => exact zero_le_one
  | perm _ _ ih => exact ih
  | trace _ ih => exact mul_nonneg (Real.sqrt_nonneg _) ih

theorem bound (a : Op r s t) (P : Tensor (TangentSpace I p) 0 r) (Q : Tensor (TangentSpace I p) 0 s) :
    hg.tensorNorm (a.eval (hg.flat p) P Q) ≤ a.cost * (hg.tensorNorm P * hg.tensorNorm Q) := by
  induction a with
  | tensor => rw [eval,cost,one_mul,norm_product hg]
  | perm a e ih => rw [eval,cost,norm_permute hg]; exact ih
  | trace a ih =>
    rw [eval,cost,mul_assoc]
    exact (norm_trace hg _).trans (mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _))

end Op
end Curvature.Hilbert.Commuted
