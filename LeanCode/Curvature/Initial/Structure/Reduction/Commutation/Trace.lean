import Curvature.Initial.Structure.Sources.Trace
import Curvature.Tensor.Derivative.Metric
import Curvature.Tensor.Derivative.Rules

/-!
# Differentiating the divergence trace on the given open set

First raise slot one of the derivative tensor. The remaining
contraction is between its new upper slot and the derivative slot.
Both commute with differentiation by metric compatibility.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Reduction
open Tensor Tensor.WeightedContractions

variable {V M ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g k : BilinearField 𝓘(ℝ,V) M} {U : Set M} {p : M}
    [Fintype ι] [DecidableEq ι]

local notation "I" => 𝓘(ℝ,V)

theorem cov_trace (hg : SmoothMetric I g) (ho : IsOpen U) (hp : p ∈ U)
    {F : Field V M 0 3} (hF : RegularOn (finBasis ℝ V) ∞ F U) (X : TangentField V M) :
    covAlong (finBasis ℝ V) hg X (fun q => tracePair (hg.flat q) (F q)) p =
      tracePair (hg.flat p) (covAlong (finBasis ℝ V) hg X F p) := by
  have ha := hg.smooth_raiseSlot (finBasis ℝ V) 0 (0 : Fin 2).succ hF
  exact (covAlong_contract hg X ho hp ha 0 0).trans
    (congrArg (contract 0 0) (covAlong_raiseSlot hg X ho hp hF 0 (0 : Fin 2).succ))

theorem frame_trace (hg : SmoothMetric I g) (T : Tensor (TangentSpace I p) 0 3)
    (Z : TangentSpace I p) (e : Basis ι ℝ (TangentSpace I p))
    (he : Observer.OrthoFrame (g p).toBilinForm e) :
    oneFormEquiv _ (tracePair (hg.flat p) T) Z =
      ∑ i, evaluate Fin.elim0 ![e i,e i,Z] T := by
  letI := tangent_finite I p
  let B : Dual ℝ (TangentSpace I p) :=
    ∑ i, (covariantEquiv _ 3 T).toLinearMap ![e i,e i,0] 2
  have hb (w) : B w = ∑ i, evaluate Fin.elim0 ![e i,e i,w] T := by
    simp only [B,LinearMap.sum_apply,MultilinearMap.toLinearMap_apply,← covariant_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw : Function.update ![e i,e i,(0 : TangentSpace I p)] 2 w = ![e i,e i,w] := by
      funext a
      fin_cases a <;> simp [Function.update]
    rw [hw]
  have H : oneFormEquiv _ (tracePair (hg.flat p) T) = B := by
    have hG : (Matrix.of fun i j => hg.flat p (e i) (e j)) = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact he i j
    apply e.ext
    intro l
    have h := tracePair_components (hg.flat p) e (hg.symm p) T ![l]
    rw [hG,inv_one,oneForm_component] at h
    simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
      if_true,components_eq_evaluate,← covariant_apply] at h
    have hw (i : ι) : e ∘ Fin.cons i (Fin.cons i ![l]) = ![e i,e i,e l] := by
      funext a
      fin_cases a <;> rfl
    rw [hb]
    simpa only [hw,← covariant_apply,Matrix.cons_val_zero] using h
  exact (DFunLike.congr_fun H Z).trans (hb Z)

end Curvature.Initial.LocalLevels.Reduction
