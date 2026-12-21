import Curvature.Geometry.Optical.Forms
import Curvature.Geometry.ObserverComparison.Vectors
import Curvature.DivCurl.Notation.Components

/-!
# Pointwise estimates for covariant tensors

Use the full Hilbert length in an orthonormal frame. In particular
the cost of inserting a direction is its length, for the ambient
metric and for an induced metric alike. Used in the proof of
`st:PI-regx:Na-equation` and the transverse trace estimate.
-/

open Module IsManifold Manifold
open scoped ContDiff Manifold Real
noncomputable section

namespace Curvature.IsRiemannian
open Tensor

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} (hg : IsRiemannian 𝓘(ℝ,V) g)
    {p : M} {d r : ℕ}

local notation "I" => 𝓘(ℝ,V)

include hg in
theorem abs_inner_le (p : M) (v w : TangentSpace I p) :
    |g p v w| ≤ √(g p v v) * √(g p w w) := by
  obtain ⟨b,hb⟩ := hg.exists_ortho p
  have hn : 0 ≤ g p v v := (hb.squared v).symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul hn, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hb.cauchy v w)

theorem abs_tensorPair_le (T S : Tensor (TangentSpace I p) r d) :
    |metricPair (hg.flat p) r d T S| ≤ hg.tensorNorm T * hg.tensorNorm S := by
  obtain ⟨b,hb⟩ := hg.exists_ortho p
  have he (i j) : hg.flat p (b i) (b j) = if i = j then 1 else 0 := hb i j
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Bochner.tensorNorm_sq,Bochner.tensorNorm_sq,metricPair_ortho he,
    metricPair_ortho he,metricPair_ortho he]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (components b r d T) (components b r d S)

private theorem square_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (TangentSpace I p)) (hb : Observer.OrthoFrame (g p).toBilinForm b)
    (T : Tensor (TangentSpace I p) 0 d) :
    hg.tensorNorm T ^ 2 = ∑ i : Fin d → ι, components b 0 d T (Fin.elim0,i) ^ 2 := by
  have he (i j) : hg.flat p (b i) (b j) = if i = j then 1 else 0 := hb i j
  rw [Bochner.tensorNorm_sq,metricPair_ortho he]
  simp only [Tensor.Index,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0,sq]

theorem insert_le (T : Tensor (TangentSpace I p) 0 (d+1)) (v : TangentSpace I p) :
    hg.tensorNorm (Tensor.insert 0 v T) ≤ √(g p v v) * hg.tensorNorm T := by
  obtain ⟨b,hb⟩ := hg.exists_ortho p
  have hn : 0 ≤ g p v v := (hb.squared v).symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [hg.square_frame b hb,mul_pow,Real.sq_sqrt hn,hg.square_frame b hb,
    DivCurl.sum_tuples_succ,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [insert_first]
  simp only [Basis.dualBasis_apply]
  change _ ≤ (g p).toBilinForm v v * _
  rw [hb.squared]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => b.repr v j)
    (fun j => components b 0 (d+1) T (Fin.elim0,Fin.cons j J))

theorem oneForm_le (T : Tensor (TangentSpace I p) 0 1) (v : TangentSpace I p) :
    |oneFormEquiv _ T v| ≤ hg.tensorNorm T * √(g p v v) := by
  letI := tangent_finite I p
  rw [← insert_oneForm, ← metricNorm_scalar (hg.flat p),mul_comm]
  exact hg.insert_le T v

theorem eval_two_le (T : Tensor (TangentSpace I p) 0 2) (v w : TangentSpace I p) :
    |evaluate Fin.elim0 ![v,w] T| ≤ hg.tensorNorm T * √(g p v v) * √(g p w w) := by
  letI := tangent_finite I p
  have h := hg.oneForm_le (Tensor.insert 0 v T) w
  rw [← insert_oneForm,← Optical.value_scalar _ Fin.elim0,
    Optical.value_insert,Optical.value_insert] at h
  rw [mul_comm (hg.tensorNorm T)]
  exact h.trans (mul_le_mul_of_nonneg_right (hg.insert_le T v) (Real.sqrt_nonneg _))

theorem eval_three_le (T : Tensor (TangentSpace I p) 0 3) (v w z : TangentSpace I p) :
    |evaluate Fin.elim0 ![v,w,z] T| ≤
      hg.tensorNorm T * √(g p v v) * √(g p w w) * √(g p z z) := by
  letI := tangent_finite I p
  have h := hg.eval_two_le (Tensor.insert 0 v T) w z
  change |Optical.value (Tensor.insert 0 v T) ![w,z]| ≤ _ at h
  rw [Optical.value_insert] at h
  rw [mul_comm (hg.tensorNorm T)]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hg.insert_le T v) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem form_le (B : BilinearField I M) (p : M) (v w : TangentSpace I p) :
    |B p v w| ≤ hg.tensorNorm (ofFormField B p) * √(g p v v) * √(g p w w) := by
  letI := tangent_finite I p
  have h := hg.eval_two_le (ofFormField B p) v w
  rw [ofFormField,ofBilinear_apply] at h
  exact h

end Curvature.IsRiemannian
