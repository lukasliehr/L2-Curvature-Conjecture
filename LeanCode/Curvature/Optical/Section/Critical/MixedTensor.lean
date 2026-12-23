import Curvature.DivCurl.Notation.Components
import Curvature.Geometry.Bochner.Norm
import Curvature.Geometry.TensorEvaluation
import Curvature.Optical.Section.Critical.Magnitude
import Curvature.Tensor.Derivative.Inverse

/-!
# Lengths of mixed tensors

For `st:short-null:fixed:traces`(2). In the moving frame of the tensor derivative both the metric
and the inverse metric have zero derivative. Thus the pairing of mixed tensors obeys the product
rule for the induced connection, and the length of a smooth mixed tensor together with the length
of its covariant derivative satisfies the hypotheses of the regularized section traces.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Section.Critical
open Atlas Tensor

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} [Fintype ι] [DecidableEq ι] {r s : ℕ}
    {F G : Field E M r s} {b : Basis ι ℝ E}
local notation "I" => 𝓘(ℝ,E)

private theorem pair_expansion (hg : SmoothMetric I g) {x : M}
    (B : Basis ι ℝ (TangentSpace I x)) (A D : Tensor (TangentSpace I x) r s) :
    metricPair (hg.flat x) r s A D = ∑ i : Index ι r s, ∑ j : Index ι r s,
      components B r s A i * components B r s D j *
        ((∏ a, components B 0 2 (ofFormField g x) (Fin.elim0,![i.1 a,j.1 a])) *
          ∏ a, components B 2 0 (hg.inverseTensorField x) (![i.2 a,j.2 a],Fin.elim0)) := by
  have hh (i j : ι) :
      components B 2 0 (hg.inverseTensorField x) (![i,j],Fin.elim0) =
        (Matrix.of fun a b => hg.flat x (B a) (B b))⁻¹ i j := by
    rw [SmoothMetric.inverseTensorField,inverseTensor_components _ _ _ (hg.symm x)]
    rfl
  rw [metricPair_components B _ (hg.symm x)]
  simp only [hh,metric_components]
  rfl

/-- The pairing of smooth mixed tensors is smooth. -/
theorem mixed_smooth (hg : SmoothMetric I g) (hF : RegularOn b ∞ F univ)
    (hG : RegularOn b ∞ G univ) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => metricPair (hg.flat x) r s (F x) (G x)) := by
  intro x
  let c := chartAt E x
  have hc : c ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source _ _
  let f := fun y => ∑ i : Index ι r s, ∑ j : Index ι r s,
    inChart b c F i.1 i.2 y * inChart b c G j.1 j.2 y *
      ((∏ a, inChart b c (ofFormField g) Fin.elim0 ![i.1 a,j.1 a] y) *
        ∏ a, inChart b c hg.inverseTensorField ![i.2 a,j.2 a] Fin.elim0 y)
  have hf : ContDiffOn ℝ ∞ f (c.target ∩ c.symm ⁻¹' univ) := by
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact ((hF c hc _ _).mul (hG c hc _ _)).mul
      ((contDiffOn_prod fun a _ => smooth_metric hg b c hc _ _).mul
        (contDiffOn_prod fun a _ => hg.smooth_inverseTensorField b c hc _ _))
  rw [preimage_univ,inter_univ] at hf
  refine ((hf.contDiffAt (c.open_target.mem_nhds (c.map_source hx))).comp_contMDiffAt
    (contMDiffAt_of_mem_maximalAtlas hc hx)).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply,f,inChart_apply b hc hy]
  exact pair_expansion hg (coordinateBasis hc hy b) _ _

/-- The induced connection on mixed tensors is compatible with the pairing. -/
theorem mixed_derivative (hg : SmoothMetric I g) (hF : RegularOn b ∞ F univ)
    (hG : RegularOn b ∞ G univ) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => metricPair (hg.flat y) r s (F y) (G y)) x v =
      metricPair (hg.flat x) r s (covAt b hg F x v) (G x) +
      metricPair (hg.flat x) r s (F x) (covAt b hg G x v) := by
  let X : TangentField E M := fun _ => v
  let B := preferred b x
  let e : Fin 0 → ι := Fin.elim0
  let H := fun (i j : Index ι r s) t =>
    (∏ a, movingEntries b g X x (ofFormField g) e ![i.1 a,j.1 a] t) *
      ∏ a, movingEntries b g X x hg.inverseTensorField ![i.2 a,j.2 a] e t
  have hH (i j : Index ι r s) : HasDerivAt (H i j) 0 0 := by
    have h₁ (a : Fin r) : HasDerivAt
        (movingEntries b g X x (ofFormField g) e ![i.1 a,j.1 a]) 0 0 := by
      have h := moving_derivative hg X isOpen_univ (mem_univ x) (smooth_metric hg b)
        e ![i.1 a,j.1 a]
      rw [covAlong,covAt_metric,map_zero,Pi.zero_apply] at h
      exact h
    have h₂ (a : Fin s) : HasDerivAt
        (movingEntries b g X x hg.inverseTensorField ![i.2 a,j.2 a] e) 0 0 := by
      have h := moving_derivative hg X isOpen_univ (mem_univ x)
        (hg.smooth_inverseTensorField b) ![i.2 a,j.2 a] e
      rw [covAlong_inverse,map_zero,Pi.zero_apply] at h
      exact h
    have h := (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun a _ => h₁ a)).mul
      (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun a _ => h₂ a))
    simp only [smul_zero,Finset.sum_const_zero,zero_mul,mul_zero,add_zero] at h
    exact h
  have he (i j : Index ι r s) :=
    ((moving_derivative hg X isOpen_univ (mem_univ x) hF i.1 i.2).mul
      (moving_derivative hg X isOpen_univ (mem_univ x) hG j.1 j.2)).mul (hH i j)
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => he i j
  have hs := (mixed_smooth hg hF hG).contMDiffOn (s := univ)
  have hu := moving_derivative hg X isOpen_univ (mem_univ x)
    (smooth_scalar b isOpen_univ hs) e e
  rw [covAlong_scalar hg b X isOpen_univ (mem_univ x) hs,scalar_component,scalar,
    LinearEquiv.apply_symm_apply] at hu
  refine (hu.unique (hd.congr_of_eventuallyEq ?_)).trans ?_
  · filter_upwards [moving_basis b g X isOpen_univ (mem_univ x)] with t ht
    obtain ⟨q,_,C,_,hm⟩ := ht
    simp only [H,Pi.mul_apply,hm,scalar_component,scalar,LinearEquiv.apply_symm_apply]
    exact pair_expansion hg C _ _
  · rw [pair_expansion hg B,pair_expansion hg B]
    simp only [H,mul_zero,add_zero,moving_zero,add_mul,Finset.sum_add_distrib]
    rfl

/-- Insertion of a vector into the first covariant slot of a mixed tensor. -/
theorem mixed_insert_le (hg : IsRiemannian I g) {p : M}
    (T : Tensor (TangentSpace I p) r (s+1)) (v : TangentSpace I p) :
    hg.tensorNorm (Tensor.insert 0 v T) ≤ √(g p v v) * hg.tensorNorm T := by
  obtain ⟨B,hB⟩ := hg.exists_ortho p
  have he (i j) : hg.flat p (B i) (B j) = if i = j then 1 else 0 := hB i j
  have hn : 0 ≤ g p v v := (hB.squared v).symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt hn,Bochner.tensorNorm_sq,Bochner.tensorNorm_sq,metricPair_ortho he,
    metricPair_ortho he]
  simp only [Tensor.Index,Fintype.sum_prod_type,← sq]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [DivCurl.sum_tuples_succ,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [insert_first]
  simp only [Basis.dualBasis_apply]
  change _ ≤ (g p).toBilinForm v v * _
  rw [hB.squared]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B.repr v j)
    (fun j => components B r (s+1) T (A,Fin.cons j J))

/-- The length of a smooth mixed tensor and of its covariant derivative. -/
theorem tensor_magnitude (hg : IsRiemannian I g) (hF : RegularOn b ∞ F univ) :
    Magnitude g (fun p => hg.tensorNorm (F p))
      (fun p => hg.tensorNorm (covariantDerivative b hg.toSmoothMetric F p)) where
  nonneg _ := Real.sqrt_nonneg _
  smooth := by
    simp only [Bochner.tensorNorm_sq]
    exact mixed_smooth hg.toSmoothMetric hF hF
  bound p v := by
    let A := covAt b hg.toSmoothMetric F p v
    have hp : metricPair (hg.flat p) r s (F p) A = metricPair (hg.flat p) r s A (F p) := by
      obtain ⟨B,hB⟩ := hg.exists_ortho p
      have he (i j) : hg.flat p (B i) (B j) = if i = j then 1 else 0 := hB i j
      rw [metricPair_ortho he,metricPair_ortho he]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hcs : |metricPair (hg.flat p) r s A (F p)| ≤ hg.tensorNorm A * hg.tensorNorm (F p) :=
      hg.abs_tensorPair_le _ _
    have hq : mvfderiv I (fun y => hg.tensorNorm (F y) ^ 2) p v =
        2 * metricPair (hg.flat p) r s A (F p) := by
      simp only [Bochner.tensorNorm_sq]
      rw [mixed_derivative hg.toSmoothMetric hF hF,hp,two_mul]
    have hi := mixed_insert_le hg (covariantDerivative b hg.toSmoothMetric F p) v
    rw [covariantDerivative_insert] at hi
    rw [hq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (hcs.trans
      (mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
        (by ring)

end Curvature.Optical.Section.Critical
