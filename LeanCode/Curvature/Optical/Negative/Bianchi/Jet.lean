import Curvature.Geometry.Optical.Evaluation
import Curvature.Geometry.CurvatureTensor
import Curvature.Geometry.DifferentialBianchi
import Curvature.Introduction.Size.Ricci

/-!
# Differentiating a curvature entry

Lemma 73.7 (`st:mainresultpres:retained-null:bianchi`). The normal
product uses the product model ℝ × E. Work in any finite-dimensional
model and basis to identify the first curvature jet, then expand the
derivative on all four local test fields.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Bianchi
open Tensor Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {g : BilinearField 𝓘(ℝ,E) M}
    (hg : SmoothMetric 𝓘(ℝ,E) g) {p : M}

local notation "I" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

theorem derivative (b : Basis ι ℝ E) :
    covariantDerivative b hg hg.curvatureTensor = hg.jetTensor 1 := by
  letI := FiniteDimensional.complete ℝ E
  funext p
  letI := tangent_finite I p
  let χ := chartAt E p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source E p
  have hx := χ.map_source hp
  have hr : MetricRepresentative I g p p (coefficients χ g) χ.target :=
    ⟨by rwa [extChartAt_source],hx,hg.chart_metric hχ,
      fun _ h => (chartMetric_eq_coefficients g p h.2).symm⟩
  have ha := ((hg.chart_metric hχ).smooth_curvature.contDiffAt
    (χ.open_target.mem_nhds hx)).differentiableAt (by simp)
  apply (components (preferred b p) 0 5).injective
  funext ⟨i,k⟩
  rw [covariantDerivative,LinearEquiv.apply_symm_apply,components_eq_evaluate,← covariant_apply,
    SmoothMetric.jetTensor,LinearEquiv.apply_symm_apply,hg.jet_eq
      (chartExtensions_of_smooth contMDiff_id) hr]
  have hv : (fun l => chartD I p p (preferred b p (k l))) = b ∘ k :=
    funext fun _ => (differential hχ hp).apply_symm_apply _
  change _ = curvatureJet (coefficients χ g) 1 (χ p)
    (fun l => chartD I p p (preferred b p (k l)))
  rw [hv,curvatureJet,covJet_succ,covJet_zero]
  exact (covDeriv_components (g := g) (F := hg.curvatureTensor) (x := χ p)
    (A := curvature (coefficients χ g)) b χ ha i k
    (fun l => eventuallyEq_of_mem (χ.open_target.mem_nhds hx)
      fun _ hy => hg.curvatureTensor_inChart b hχ i l hy)).symm

def entry (X Y Z W : TangentField E M) (p : M) := hg.four p (X p) (Y p) (Z p) (W p)

def slots (D X Y Z W : TangentField E M) (p : M) :=
  hg.four p (hg.cov D X p) (Y p) (Z p) (W p) +
    hg.four p (X p) (hg.cov D Y p) (Z p) (W p) +
    hg.four p (X p) (Y p) (hg.cov D Z p) (W p) +
    hg.four p (X p) (Y p) (Z p) (hg.cov D W p)

theorem product_rule {U : Set M} (ho : IsOpen U) (hp : p ∈ U) (D : TangentField E M)
    {X Y Z W : TangentField E M} (hX : SmoothOn X U) (hY : SmoothOn Y U)
    (hZ : SmoothOn Z U) (hW : SmoothOn W U) :
    hg.jet 1 p ![D p,X p,Y p,Z p,W p] =
      act D (entry hg X Y Z W) p - slots hg D X Y Z W p := by
  letI := tangent_finite I p
  let b := finBasis ℝ E
  let F : Fin 4 → TangentField E M := ![X,Y,Z,W]
  have hF (i) : SmoothOn (F i) U := by
    fin_cases i
    · exact hX
    · exact hY
    · exact hZ
    · exact hW
  have h := covAlong_value hg ho hp (regular_mono (hg.smooth_curvatureTensor b)
    (subset_univ U)) D hF
  have ht : (fun q => value (hg.curvatureTensor q) (fun i => F i q)) = entry hg X Y Z W := by
    funext q
    rw [value, hg.curvatureTensor_apply]
    rfl
  rw [ht, covAlong, ← covariantDerivative_insert, derivative, value_insert, value,
    ← covariant_apply, SmoothMetric.jetTensor, LinearEquiv.apply_symm_apply, Fin.sum_univ_four] at h
  have hs : Fin.cons (D p) (fun i => F i p) = ![D p, X p, Y p, Z p, W p] := by
    funext i
    fin_cases i <;> rfl
  rw [hs] at h
  refine h.trans ?_
  simp only [value, hg.curvatureTensor_apply, slots]
  rfl

end Curvature.Optical.Bianchi
