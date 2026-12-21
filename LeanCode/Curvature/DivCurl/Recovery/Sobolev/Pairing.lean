import Curvature.Geometry.Bochner.Norm

/-!
# Metric differentiation of covariant tensors

For `st:a21-intrinsic-recovery:bounds`, the moving frame of the tensor
derivative gives the product rule for the inner product in every rank.
The inverse metric entries have zero derivative in this frame at the
point of evaluation.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Tensor
open Atlas

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {F G : Field E M 0 d} {b : Basis ι ℝ E}
local notation "I" => 𝓘(ℝ,E)

private theorem pair_expansion (hg : SmoothMetric I g) {x : M}
    (B : Basis ι ℝ (TangentSpace I x)) (A D : Tensor (TangentSpace I x) 0 d) :
    metricPair (hg.flat x) 0 d A D =
      ∑ i : Fin d → ι, ∑ j : Fin d → ι,
        components B 0 d A (Fin.elim0,i) * components B 0 d D (Fin.elim0,j) *
          ∏ a, components B 2 0 (hg.inverseTensorField x) (![i a,j a], Fin.elim0) := by
  have hh (i j : ι) :
      components B 2 0 (hg.inverseTensorField x) (![i,j],Fin.elim0) =
        (Matrix.of fun a b => hg.flat x (B a) (B b))⁻¹ i j := by
    rw [SmoothMetric.inverseTensorField,inverseTensor_components _ _ _ (hg.symm x)]
    rfl
  rw [metricPair_components B _ (hg.symm x)]
  simp only [Fintype.sum_prod_type, Fintype.sum_subsingleton _ Fin.elim0,
    Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty, one_mul, hh]

theorem smooth_metricPair (hg : SmoothMetric I g)
    (hF : RegularOn b ∞ F univ) (hG : RegularOn b ∞ G univ) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => metricPair (hg.flat x) 0 d (F x) (G x)) := by
  intro x
  let c := chartAt E x
  have hc : c ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source _ _
  let f := fun y => ∑ i : Fin d → ι, ∑ j : Fin d → ι,
    inChart b c F Fin.elim0 i y * inChart b c G Fin.elim0 j y *
      ∏ a, inChart b c hg.inverseTensorField ![i a,j a] Fin.elim0 y
  have hf : ContDiffOn ℝ ∞ f (c.target ∩ c.symm ⁻¹' univ) := by
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact ((hF c hc _ i).mul (hG c hc _ j)).mul
      (contDiffOn_prod fun a _ => hg.smooth_inverseTensorField b c hc _ _)
  rw [preimage_univ, inter_univ] at hf
  refine ((hf.contDiffAt (c.open_target.mem_nhds (c.map_source hx))).comp_contMDiffAt
    (contMDiffAt_of_mem_maximalAtlas hc hx)).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply, f, inChart_apply b hc hy]
  exact pair_expansion hg (coordinateBasis hc hy b) _ _

theorem mvfderiv_metricPair (hg : SmoothMetric I g)
    (hF : RegularOn b ∞ F univ) (hG : RegularOn b ∞ G univ)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => metricPair (hg.flat y) 0 d (F y) (G y)) x v =
      metricPair (hg.flat x) 0 d (covAt b hg F x v) (G x) +
      metricPair (hg.flat x) 0 d (F x) (covAt b hg G x v) := by
  let X : TangentField E M := fun _ => v
  let B := preferred b x
  let e : Fin 0 → ι := Fin.elim0
  let H := fun (i j : Fin d → ι) t =>
    ∏ a, movingEntries b g X x hg.inverseTensorField ![i a,j a] e t
  have hH (i j : Fin d → ι) : HasDerivAt (H i j) 0 0 := by
    have hh (a : Fin d) : HasDerivAt
        (movingEntries b g X x hg.inverseTensorField ![i a,j a] e) 0 0 := by
      have h := moving_derivative hg X isOpen_univ (mem_univ x)
        (hg.smooth_inverseTensorField b) ![i a,j a] e
      rw [covAlong_inverse, map_zero, Pi.zero_apply] at h
      exact h
    simpa only [smul_zero, Finset.sum_const_zero] using
      HasDerivAt.fun_finsetProd (u := Finset.univ) (fun a _ => hh a)
  have he (i j : Fin d → ι) :=
    ((moving_derivative hg X isOpen_univ (mem_univ x) hF e i).mul
      (moving_derivative hg X isOpen_univ (mem_univ x) hG e j)).mul (hH i j)
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => he i j
  have hs := (smooth_metricPair hg hF hG).contMDiffOn (s := univ)
  have hu := moving_derivative hg X isOpen_univ (mem_univ x)
    (smooth_scalar b isOpen_univ hs) e e
  rw [covAlong_scalar hg b X isOpen_univ (mem_univ x) hs, scalar_component, scalar,
    LinearEquiv.apply_symm_apply] at hu
  refine (hu.unique (hd.congr_of_eventuallyEq ?_)).trans ?_
  · filter_upwards [moving_basis b g X isOpen_univ (mem_univ x)] with t ht
    obtain ⟨q, _, C, _, hm⟩ := ht
    simp only [H, Pi.mul_apply, hm, scalar_component, scalar, LinearEquiv.apply_symm_apply]
    exact pair_expansion hg C _ _
  · rw [pair_expansion hg B, pair_expansion hg B]
    simp only [H, mul_zero, add_zero, moving_zero, add_mul, Finset.sum_add_distrib]
    rfl

end Curvature.Tensor
