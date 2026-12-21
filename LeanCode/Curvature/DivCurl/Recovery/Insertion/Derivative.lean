import Curvature.DivCurl.Recovery.Insertion.Extension

/-!
# Covariant derivative of a restricted jet

For `st:a21-intrinsic-recovery:bounds`, insert the new spatial direction first.
In each old position the correction switches a normal input to the
included shape vector or a spatial input to a multiple of the normal.
Both switches have negative sign in the timelike convention.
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
    {o : TimeOrientation J g} {h : MaximalVacuum (E := E) g j T o} {p : M}

local notation "I" => 𝓘(ℝ,E)
local notation "χ" => chartAt E p
local notation "hχ" => chart_mem_maximalAtlas («I» := 𝓘(ℝ,E)) (n := ∞) p

local notation "D" => Tensor.modelDirection E p

namespace Extension

variable (A : h.Extension p)

theorem correction_push {s : ℕ} (τ : Finset (Fin s)) (u : TangentSpace I p)
    (v : Fin (s - τ.card) → TangentSpace I p) (i : Fin s) :
    fderiv ℝ (h.collarMap p) (χ p,0) (correction τ (A.slice.N (χ p)) A.slice.L.toLinearMap
      (A.slice.b (χ p) (D u)) (A.slice.shape (χ p) (D u)) (D ∘ v) i) =
    chartD J (j p) (j p) (correction τ (T p) (mfderiv I J j p).toLinearMap
      (h.k p u) (h.kSharp p u) v i) := by
  have hp := mem_chart_source E p
  have hj := mem_extChartAt_source («I» := J) (j p)
  obtain ⟨i,rfl⟩ := (slotOrder τ).surjective i
  cases i with
  | inl i =>
    simp only [correction,Equiv.symm_apply_apply,Sum.elim_inl,A.shape_inChart]
    exact A.tangent_push hp hj _
  | inr i =>
    simp only [correction,Equiv.symm_apply_apply,Sum.elim_inr,Function.comp_apply,map_smul]
    rw [A.normal_push hp hj,A.second A.center,coefficients_apply hχ hp]
    change h.k p ((D).symm (D u)) ((D).symm (D (v i))) • _ = _
    rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem U_deriv_inChart (b : Basis ι ℝ E) (a : ℕ) (τ : Finset (Fin (4+a)))
    (u : TangentSpace I p) (v : Fin (4+a-τ.card) → TangentSpace I p) :
    letI := tangent_finite I p
    let V := arguments τ (A.slice.N (χ p)) A.slice.L.toLinearMap (D ∘ v)
    Tensor.covariantEquiv _ _
      (Tensor.covariantDerivative b h.spatial.toSmoothMetric (h.U a τ) p) (Fin.cons u v) =
      curvatureJet A.slice.g (a+1) (A.slice.L (χ p)) (Fin.cons (A.slice.L (D u)) V) -
        ∑ i, curvatureJet A.slice.g a (A.slice.L (χ p))
          (Function.update V i (correction τ (A.slice.N (χ p)) A.slice.L.toLinearMap
            (A.slice.b (χ p) (D u)) (A.slice.shape (χ p) (D u)) (D ∘ v) i)) := by
  letI := FiniteDimensional.complete ℝ E
  letI := tangent_finite I p
  let G := curvatureJet A.slice.g a
  let L := A.slice.L
  let R := Insertion.restrict τ (A.slice.N (χ p)) L
  have hd : DifferentiableAt ℝ G (L (χ p)) :=
    ((A.slice.ambient.smooth_curvatureJet a).contDiffAt
      (A.slice.ambient.isOpen.mem_nhds A.center)).differentiableAt (by simp)
  have he : DifferentiableAt ℝ (fun y => R (G (L y))) (χ p) :=
    R.differentiableAt.comp _ (hd.comp _ L.differentiableAt)
  rw [Insertion.derivative_chart b h.spatial.toSmoothMetric he (A.U_inChart b a τ),
    Fin.comp_cons]
  exact Insertion.covDeriv_restrict τ (A.slice.N (χ p)) L hd (christoffel A.slice.g)
    (christoffel A.slice.h) (D u) (A.slice.b (χ p) (D u)) (A.slice.shape (χ p) (D u))
    (A.normal_christoffel _) (A.slice.split_christoffel A.center _) _

end Extension

/-- All orders, including any number of temporal derivative slots and
the scalar case. The ambient jet is evaluated on actual tangent vectors. -/
theorem U_deriv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : MaximalVacuum (E := E) g j T o) (b : Basis ι ℝ E) (a : ℕ)
    (τ : Finset (Fin (4+a))) (p : M) (u : TangentSpace I p)
    (v : Fin (4+a-τ.card) → TangentSpace I p) :
    letI := tangent_finite I p
    letI := tangent_finite J (j p)
    let V := arguments τ (T p) (mfderiv I J j p).toLinearMap v
    Tensor.covariantEquiv _ _
      (Tensor.covariantDerivative b h.spatial.toSmoothMetric (h.U a τ) p) (Fin.cons u v) =
      Tensor.covariantEquiv _ _ (h.W (a+1) p) (Fin.cons (mfderiv I J j p u) V) -
        ∑ i, Tensor.covariantEquiv _ _ (h.W a p)
          (Function.update V i (correction τ (T p) (mfderiv I J j p).toLinearMap
            (h.k p u) (h.kSharp p u) v i)) := by
  letI := tangent_finite I p
  letI := tangent_finite J (j p)
  obtain ⟨A⟩ := h.local_extension p
  have hp := mem_chart_source E p
  have hj := mem_extChartAt_source («I» := J) (j p)
  rw [A.U_deriv_inChart b a τ]
  refine congrArg₂ (· - ·) (A.W_inChart hp hj A.center (a+1) _ _ ?_).symm
    (Finset.sum_congr rfl fun i _ => (A.W_inChart hp hj A.center a _ _ ?_).symm)
  · intro l
    cases l using Fin.cases with
    | zero => exact A.tangent_push hp hj u
    | succ l => exact A.arguments_push hp hj τ v l
  · intro l
    by_cases he : l = i
    · subst l
      rw [Function.update_self,Function.update_self]
      exact A.correction_push τ u v i
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      exact A.arguments_push hp hj τ v l

end Curvature.DivCurl.MaximalVacuum
