import Curvature.DivCurl.Recovery.Sobolev.Kato

/-!
# C¹ covariant fields in a moving basis

For `st:first-optical:connection-lapse:trace`, only first
derivatives of the components are assumed. Use the same first-order
frame change as the tensor product rule and differentiate the scalar
pairing directly on its coordinate line.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse
open Atlas Chart Tensor

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {F G : Field E M 0 d} {b : Basis ι ℝ E}
local notation "I" => 𝓘(ℝ,E)

private theorem moving (hg : SmoothMetric I g) (X : TangentField E M)
    {p : M} (hF : RegularOn b 1 F univ) (J : Fin d → ι) :
    HasDerivAt (movingEntries b g X p F Fin.elim0 J)
      (components (preferred b p) 0 d (covAlong b hg X F p) (Fin.elim0,J)) 0 := by
  let c := chartAt E p
  let x := c p
  let v := modelDirection E p (X p)
  let L := christoffel (coefficients c g) x v
  have hc : c ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have h₁ := frameMatrix_jet b (motion_deriv L) (motion_zero L)
  have h₂ := frameMatrix_jet b (motion_inverse_deriv L) (by simp)
  have en : frameMatrix b (-L) = -frameMatrix b L := map_neg (LinearMap.toMatrix b b) L.toLinearMap
  rw [en] at h₂
  have hv : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h : MatrixJet (fun t => chartArray b c F (x + t • v)) (chartArray b c F x)
      (directional b c F x v) := by
    refine ⟨by simp,fun i j => ?_⟩
    have H := hF c hc i j
    rw [preimage_univ,inter_univ] at H
    have hn : x + (0:ℝ) • v ∈ c.target := by
      rw [zero_smul,add_zero]
      exact c.map_source (mem_chart_source _ _)
    have hh := ((H.contDiffAt (c.open_target.mem_nhds hn)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hv
    rw [zero_smul,add_zero] at hh
    exact hh
  have ha := ((h₁.power 0).mul h).mul (h₂.power d)
  have hneg : powerDifferential d 1 (-frameMatrix b L) = -infinitesimal d (frameMatrix b L) :=
    infinitesimal_neg _ _
  simp only [powerMatrix_one,Matrix.one_mul,Matrix.mul_one,hneg,Matrix.mul_neg,
    ← sub_eq_add_neg] at ha
  rw [add_comm _ (directional b c F x v)] at ha
  simp only [covAlong,covAt,LinearEquiv.apply_symm_apply]
  exact ha.deriv Fin.elim0 J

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

theorem pair_C1 (hg : SmoothMetric I g)
    (hF : RegularOn b 1 F univ) (hG : RegularOn b 1 G univ) :
    ContMDiff I 𝓘(ℝ,ℝ) 1 (fun x => metricPair (hg.flat x) 0 d (F x) (G x)) := by
  intro x
  let c := chartAt E x
  have hc : c ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source _ _
  let f := fun y => ∑ i : Fin d → ι, ∑ j : Fin d → ι,
    inChart b c F Fin.elim0 i y * inChart b c G Fin.elim0 j y *
      ∏ a, inChart b c hg.inverseTensorField ![i a,j a] Fin.elim0 y
  have hf : ContDiffOn ℝ 1 f (c.target ∩ c.symm ⁻¹' univ) := by
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact ((hF c hc _ i).mul (hG c hc _ j)).mul
      (contDiffOn_prod fun a _ => (hg.smooth_inverseTensorField b c hc _ _).of_le (by simp))
  rw [preimage_univ, inter_univ] at hf
  refine ((hf.contDiffAt (c.open_target.mem_nhds (c.map_source hx))).comp_contMDiffAt
    ((contMDiffAt_of_mem_maximalAtlas hc hx).of_le (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply, f, inChart_apply b hc hy]
  exact pair_expansion hg (coordinateBasis hc hy b) _ _

theorem metricPair_derivative (hg : SmoothMetric I g)
    (hF : RegularOn b 1 F univ) (hG : RegularOn b 1 G univ)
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
    ((moving hg X (p := x) hF i).mul
      (moving hg X (p := x) hG j)).mul (hH i j)
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => he i j
  let c := chartAt E x
  let f := fun y => metricPair (hg.flat y) 0 d (F y) (G y)
  let u := modelDirection E x v
  have hc : c ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hf : DifferentiableAt ℝ (f ∘ c.symm) (c x) :=
    ((pair_C1 hg hF hG).mdifferentiable one_ne_zero _ |>.comp _
      ((contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx)).mdifferentiableAt
        (by simp))).differentiableAt
  have he' : f =ᶠ[𝓝 x] (f ∘ c.symm) ∘ c :=
    (c.open_source.eventually_mem hx).mono fun q hq => (congrArg f (c.left_inv hq)).symm
  have hv : HasDerivAt (fun t : ℝ => c x + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add (c x)
  have hf' : DifferentiableAt ℝ (f ∘ c.symm) (c x + (0:ℝ) • u) := by simpa using hf
  have hu := hf'.hasFDerivAt.comp_hasDerivAt 0 hv
  rw [zero_smul,add_zero] at hu
  refine (act_coord hc hx he' hf X).trans ((hu.unique (hd.congr_of_eventuallyEq ?_)).trans ?_)
  · filter_upwards [moving_basis b g X isOpen_univ (mem_univ x)] with t ht
    obtain ⟨q, _, C, hq, hm⟩ := ht
    change f (c.symm (c x + t • u)) = _
    rw [← show q = c.symm (c x + t • u) from hq]
    simp only [H,Pi.mul_apply,hm]
    exact pair_expansion hg C _ _
  · rw [pair_expansion hg B,pair_expansion hg B]
    simp only [H,mul_zero,add_zero,moving_zero,add_mul,Finset.sum_add_distrib]
    rfl

end Curvature.Optical.Lapse
