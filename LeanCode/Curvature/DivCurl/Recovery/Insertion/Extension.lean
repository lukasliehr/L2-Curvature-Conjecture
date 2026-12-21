import Curvature.DivCurl.Recovery.Insertion.Algebra

/-!
# Ambient jets in the straightened extension

For `st:a21-intrinsic-recovery:bounds`, use one open representative at
each base point for all nearby spatial components and all jet orders.
In the product chart the slice has constant normal and inclusion,
including when the image in the original spacetime touches a face.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

open Tensor.WeightedContractions Chart Atlas Hypersurface

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} {h : MaximalVacuum (E := E) g j T o} {p q : M}

local notation "I" => 𝓘(ℝ,E)
local notation "χ" => chartAt E p
local notation "hχ" => chart_mem_maximalAtlas («I» := 𝓘(ℝ,E)) (n := ∞) p

/-- Raise the second slot using the induced metric. -/
def kSharp (h : MaximalVacuum (E := E) g j T o) (p : M) :
    Module.End ℝ (TangentSpace I p) :=
  (h.spatial.flat p).symm.toLinearMap.comp (h.k p).toBilinForm

theorem kSharp_lower (h : MaximalVacuum (E := E) g j T o) (p : M)
    (u v : TangentSpace I p) :
    inducedField I J j g p (h.kSharp p u) v = h.k p u v :=
  h.spatial.sharp_apply ((h.k p).toBilinForm u) v

namespace Extension

variable (A : h.Extension p)

theorem W_inChart (hq : q ∈ (χ).source) (hj : j q ∈ (extChartAt J (j p)).source)
    (hy : χ q ∈ A.region) (a : ℕ) (v : Fin (4+a) → TangentSpace J (j q))
    (V : Fin (4+a) → E × ℝ)
    (he : ∀ i, fderiv ℝ (h.collarMap p) (χ q,0) (V i) = chartD J (j p) (j q) (v i)) :
    letI := tangent_finite J (j q)
    Tensor.covariantEquiv _ _ (h.W a q) v =
      curvatureJet A.slice.g a (A.slice.L (χ q)) V := by
  letI := tangent_finite J (j q)
  have hy' := A.in_domain hy
  rw [position_apply hq] at hy'
  rw [h.W_apply]
  change h.ambient.jet a (j q) v = curvatureJet A.productMetric a (χ q, 0) V
  have H := A.pull.curvatureJet_map a (x := (χ q,0)) hy V
  rw [h.collar_position hq] at H
  rw [h.ambient.jet_on h.atlas A.rep a hj hy',productMetric,H]
  exact congrArg (curvatureJet A.metric a (extChartAt J (j p) (j q))) (funext he).symm

theorem tangent_push (hq : q ∈ (χ).source) (hj : j q ∈ (extChartAt J (j p)).source)
    (u : TangentSpace I q) :
    fderiv ℝ (h.collarMap p) (χ q, 0) (A.slice.L (differential hχ hq u)) =
      chartD J (j p) (j q) (mfderiv I J j q u) := by
  simpa only [zero_smul,add_zero] using! h.collar_deriv hq hj u 0

theorem normal_push (hq : q ∈ (χ).source) (hj : j q ∈ (extChartAt J (j p)).source) :
    fderiv ℝ (h.collarMap p) (χ q, 0) (A.slice.N (χ p)) =
      chartD J (j p) (j q) (T q) := by
  simpa only [map_zero,one_smul,zero_add] using! h.collar_deriv hq hj 0 1

theorem arguments_push (hq : q ∈ (χ).source) (hj : j q ∈ (extChartAt J (j p)).source)
    {s : ℕ} (τ : Finset (Fin s)) (v : Fin (s - τ.card) → TangentSpace I q) (i : Fin s) :
    fderiv ℝ (h.collarMap p) (χ q,0)
      (arguments τ (A.slice.N (χ p)) A.slice.L.toLinearMap (differential hχ hq ∘ v) i) =
    chartD J (j p) (j q) (arguments τ (T q) (mfderiv I J j q).toLinearMap v i) := by
  obtain ⟨i,rfl⟩ := (slotOrder τ).surjective i
  cases i with
  | inl i =>
    simp only [arguments,Equiv.symm_apply_apply,Sum.elim_inl]
    exact A.normal_push hq hj
  | inr i =>
    simp only [arguments,Equiv.symm_apply_apply,Sum.elim_inr,Function.comp_apply]
    exact A.tangent_push hq hj _

theorem U_inChart {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (a : ℕ) (τ : Finset (Fin (4+a))) (k : Fin (4+a-τ.card) → ι) :
    Tensor.inChart b χ (h.U a τ) Fin.elim0 k =ᶠ[𝓝 (χ p)] fun y =>
      Insertion.restrict τ (A.slice.N (χ p)) A.slice.L
        (curvatureJet A.slice.g a (A.slice.L y)) (b ∘ k) := by
  filter_upwards [A.region_open.mem_nhds A.center] with y hy
  obtain ⟨q,hq,hj,rfl⟩ := A.point hy
  letI := tangent_finite I q
  letI := tangent_finite J (j q)
  rw [Tensor.inChart_apply b hχ hq,U,temporal_components,Insertion.restrict_apply]
  refine A.W_inChart hq hj hy a _ _ fun i => ?_
  have he : differential hχ hq ∘ (coordinateBasis hχ hq b ∘ k) = b ∘ k :=
    funext fun _ => (differential hχ hq).apply_symm_apply _
  have H := A.arguments_push hq hj τ (coordinateBasis hχ hq b ∘ k) i
  rw [he] at H
  exact H

theorem shape_inChart (u : TangentSpace I p) :
    A.slice.shape (χ p) (Tensor.modelDirection E p u) = Tensor.modelDirection E p (h.kSharp p u) := by
  have hp := mem_chart_source E p
  apply (A.slice.metric.invertible _ A.center).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := (differential hχ hp).surjective w
  rw [A.slice.shape_lower A.center,A.second A.center]
  change coefficients χ h.k (χ p) (differential hχ hp u) _ =
    coefficients χ (inducedField I J j g) (χ p) (differential hχ hp (h.kSharp p u)) _
  rw [coefficients_apply hχ hp,coefficients_apply hχ hp,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply,h.kSharp_lower]

theorem normal_christoffel (u : E) :
    christoffel A.slice.g (A.slice.L (χ p)) (A.slice.L u) (A.slice.N (χ p)) =
      -A.slice.L (A.slice.shape (χ p) u) := by
  have hn := A.slice.split_normal (x := χ p) A.center u
  rw [Slice.normalD_apply,Slice.along] at hn
  change fderiv ℝ (fun _ : E => ((0 : E),(1 : ℝ))) (χ p) u + _ =
    (-1 : ℝ) • A.slice.L (A.slice.shape (χ p) u) at hn
  rwa [fderiv_const_apply,zero_apply,zero_add,neg_one_smul] at hn

end Extension

end Curvature.DivCurl.MaximalVacuum
