import Curvature.Green.LogLapse.Bochner.Trace
import Curvature.DivCurl.Recovery.Sobolev.Pairing

/-!
# Differentiating squared lengths

For `st:global-maximal:lapse-W2`, metric compatibility gives the
exact directional derivative. Cauchy–Schwarz in the old slots and
the square sum over the derivative slot give the bound in the dual
metric at every point, including zeros of the tensor.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Green.LogLapse

open Harmonic (X laplacian)
open DivCurl (Frame tensorBlock)
open Bochner (dfTensor)
open Tensor

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {x : M}
    {d : ℕ} {F : Field X M 0 d} {w : M → ℝ} {k : Field X M 0 2}

theorem length_deriv (hF : RegularOn b₀ ∞ F univ) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun q => hg.tensorNorm (F q) ^ 2) x v =
      2 * metricPair (hg.flat x) 0 d (covAt b₀ hg.toSmoothMetric F x v) (F x) := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  have he (i j) : hg.flat x (e.val i) (e.val j) = if i = j then 1 else 0 := e.property i j
  simp only [Bochner.tensorNorm_sq]
  rw [mvfderiv_metricPair hg.toSmoothMetric hF hF,two_mul]
  congr 1
  rw [metricPair_ortho he,metricPair_ortho he]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem length_deriv_le (hF : RegularOn b₀ ∞ F univ) (x : M) :
    hg.differentialNorm (fun q => hg.tensorNorm (F q) ^ 2) x ≤
      2 * hg.tensorNorm (F x) * hg.tensorNorm (covariantDerivative b₀ hg.toSmoothMetric F x) := by
  let Z := covariantDerivative b₀ hg.toSmoothMetric F x
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  have he (i j) : hg.flat x (e.val i) (e.val j) = if i = j then 1 else 0 := e.property i j
  have hcs (A : Tensor (TangentSpace I x) 0 d) :
      metricPair (hg.flat x) 0 d A (F x) ^ 2 ≤
        hg.tensorNorm A ^ 2 * hg.tensorNorm (F x) ^ 2 := by
    rw [Bochner.tensorNorm_sq,Bochner.tensorNorm_sq,
      metricPair_ortho he,metricPair_ortho he,metricPair_ortho he]
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (components e.val 0 d A) (components e.val 0 d (F x))
  have hv : 0 ≤ hg.tensorNorm (F x) := Real.sqrt_nonneg _
  have hz : 0 ≤ hg.tensorNorm Z := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) hv) hz)
  rw [DivCurl.differentialNorm_sq hg _ e,mul_pow,
    hg.covariant_square_ortho e.val e.property Z,DivCurl.sum_tuples_succ,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hcs (Tensor.insert 0 (e.val i) Z)
  change mvfderiv I (fun q => hg.tensorNorm (F q) ^ 2) x (e.val i) ^ 2 ≤ _
  rw [length_deriv hg hF,← covariantDerivative_insert,mul_pow,mul_pow,mul_assoc]
  rw [hg.covariant_square_ortho e.val e.property (Tensor.insert 0 (e.val i) Z)] at h
  simp only [insert_basis] at h
  rw [mul_comm _ (hg.tensorNorm (F x) ^ 2)] at h
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem df_length (hw : ContMDiff I ℝ₀ ∞ w) (x : M) :
    hg.tensorNorm (dfTensor b₀ hg.toSmoothMetric w x) = z hg w x := by
  apply (sq_eq_sq₀ (show 0 ≤ hg.tensorNorm (dfTensor b₀ hg.toSmoothMetric w x) from
    Real.sqrt_nonneg _) (hg.differentialNorm_nonneg w x)).mp
  rw [Bochner.df_norm hg hw]
  exact f_eq hg w x

theorem df_bound (hw : ContMDiff I ℝ₀ ∞ w) (x : M) :
    hg.differentialNorm (f hg w) x ≤ 2 * z hg w x * P hg w x := by
  have h := length_deriv_le hg (regular_df hg hw) x
  rw [df_length hg hw] at h
  simp only [Bochner.df_norm hg hw] at h
  exact h

theorem dV_bound (hk : RegularOn b₀ ∞ k univ) (x : M) :
    hg.differentialNorm (V hg k) x ≤ 2 * K hg k x * dK hg k x :=
  length_deriv_le hg hk x

/-- The derivative of the squared gradient is twice the Hessian
evaluated on the direction and the gradient, in that order. -/
theorem df_apply (hw : ContMDiff I ℝ₀ ∞ w) (x : M) (v : TangentSpace I x) :
    mvfderiv I (f hg w) x v =
      2 * oneFormEquiv _ (Tensor.insert 0 v (hessian b₀ hg.toSmoothMetric w x))
        (gradient I g w x) := by
  have h := length_deriv hg (regular_df hg hw) x v
  have he : oneFormEquiv _ (dfTensor b₀ hg.toSmoothMetric w x) = hg.flat x (gradient I g w x) := by
    ext a
    rw [Bochner.df_apply _ hw,hg.flat_apply,hg.gradient_pairing]
  simp only [Bochner.df_norm hg hw] at h
  rw [metricPair_oneForm,he,LinearEquiv.symm_apply_apply,← covariantDerivative_insert] at h
  exact h

theorem energy_cross (hw : ContMDiff I ℝ₀ ∞ w) (e : Frame hg x) :
    let A := tensorBlock e.val (hessian b₀ hg.toSmoothMetric w x)
    let v := fun i => mvfderiv I w x (e.val i)
    mvfderiv I (f hg w) x (gradient I g w x) = 2 * ∑ i, ∑ j, A i j * (v i * v j) := by
  dsimp only
  rw [← gradient_sum hg e,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [df_apply hg hw]
  let T := Tensor.insert 0 (e.val i) (hessian b₀ hg.toSmoothMetric w x)
  have he (j : Spatial) : oneFormEquiv _ T (e.val j) =
      tensorBlock e.val (hessian b₀ hg.toSmoothMetric w x) i j := by
    have h := oneForm_component e.val T Fin.elim0 ![j]
    unfold T at h
    rw [insert_basis] at h
    have hi : Fin.cons i (α := fun _ => Spatial) ![j] = ![i,j] := by
      funext a
      fin_cases a <;> rfl
    rw [hi] at h
    exact h.symm
  have ha : oneFormEquiv _ T (gradient I g w x) =
      ∑ j, mvfderiv I w x (e.val j) * tensorBlock e.val (hessian b₀ hg.toSmoothMetric w x) i j := by
    conv_lhs => rw [← e.val.sum_repr (gradient I g w x)]
    simp only [map_sum,map_smul,smul_eq_mul,gradient_coord hg,he]
  rw [ha,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Curvature.Green.LogLapse
