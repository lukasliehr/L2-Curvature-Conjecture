import Curvature.Initial.LevelData.Traces
import Curvature.Introduction.Size.Ricci
import Curvature.Hypersurface.Codazzi
import Curvature.Geometry.DifferentialBianchi.Lower

/-!
# Covariant differentiation of a bilinear field in a chart

The preferred basis identifies the component formula with the
multilinear expression in the same chart. Transport back to
arbitrary tangent vectors preserves the order of the three slots.

For `st:initial-angular:structure`, part (e).
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Derivative
open Atlas Tensor Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g k : BilinearField 𝓘(ℝ,E) M}

local notation "I" => 𝓘(ℝ,E)

theorem form_derivative (b : Basis ι ℝ E) (hg : SmoothMetric I g)
    (p : M) (hk : DifferentiableAt ℝ (coefficients (chartAt E p) k) (chartAt E p p))
    (v w z : TangentSpace I p) :
    evaluate Fin.elim0 ![v,w,z] (covariantDerivative b hg (ofFormField k) p) =
      formD (coefficients (chartAt E p) g) (coefficients (chartAt E p) k) (chartAt E p p)
        (modelDirection E p v) (modelDirection E p w) (modelDirection E p z) := by
  letI := tangent_finite I p
  let χ := chartAt E p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source E p
  have hx := χ.map_source hp
  let L := modelDirection E p
  let A := covTwo (E := E) ∘ coefficients χ k
  let B := covDeriv (christoffel (coefficients χ g)) A (χ p)
  let T := B.toMultilinearMap.compLinearMap (fun _ => L.toLinearEquiv.toLinearMap)
  have he : covariantDerivative b hg (ofFormField k) p =
      (covariantEquiv (TangentSpace I p) 3).symm T := by
    apply (components (preferred b p) 0 3).injective
    funext ⟨i,j⟩
    rw [covariantDerivative,LinearEquiv.apply_symm_apply,components_eq_evaluate,← covariant_apply,
      LinearEquiv.apply_symm_apply]
    have hA : DifferentiableAt ℝ A (χ p) := (covTwo (E := E)).differentiableAt.comp _ hk
    have hc := covDeriv_components (g := g) (F := ofFormField k) b χ hA i j
      (fun r => (χ.open_target.eventually_mem hx).mono fun _ hy =>
        Tensor.inChart_ofFormField b hχ k i r hy)
    have hv : (fun a => L (preferred b p (j a))) = b ∘ j :=
      funext fun _ => L.apply_symm_apply _
    change _ = B (fun a => L (preferred b p (j a)))
    rw [hv]
    exact hc.symm
  rw [he,← covariant_apply,LinearEquiv.apply_symm_apply]
  have hv : (fun i => L (![v,w,z] i)) = ![L v,L w,L z] := by
    funext i
    fin_cases i <;> rfl
  change B (fun i => L (![v,w,z] i)) = _
  rw [hv]
  rfl

end Curvature.Initial.LocalLevels.Derivative
