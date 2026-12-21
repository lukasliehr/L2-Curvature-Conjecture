import Curvature.Initial.Structure.Reduction.Expansion
import Curvature.Initial.Structure.Reduction.Scalar.Pair
import Curvature.Measure.Coarea.NullSetting.Smooth

/-!
# Differentiating the scalar constraint on the given domain

For `st:initial-angular:reductions`, the derivative of the squared
tensor length uses both copies of the field and the metric pairing.
The trace is then evaluated in the same ambient frame as the
commutator, keeping the differentiating direction first.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Tensor

variable {V M ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g k : BilinearField 𝓘(ℝ,V) M} {U : Set M} {p : M} {u : M → ℝ}
    (D : Data g U u) [Fintype ι] [DecidableEq ι]

local notation "I" => 𝓘(ℝ,V)
local notation "b₀" => finBasis ℝ V
local notation "H" => D.metric.toSmoothMetric

theorem scalar_regular : ContMDiff I 𝓘(ℝ,ℝ) ∞ D.metric.toSmoothMetric.scalar := by
  apply Coarea.scalar_contMDiff
  intro x a hx
  obtain ⟨G,W,hG⟩ := D.metric.toSmoothMetric.local_extension x a hx
  refine ⟨Chart.scalarCurvature G,W,hG.metric.isOpen,hG.mem,hG.metric.smooth_scalarCurvature,?_⟩
  intro z hz hW
  exact (D.metric.toSmoothMetric.scalar_eq (chartExtensions_of_smooth contMDiff_id)
    (show MetricRepresentative I g a z G W from ⟨hz,hW,hG.metric,hG.agrees⟩)).symm

theorem scalar_pairing (hk : RegularOn b₀ ∞ (ofFormField k) U) (hp : p ∈ U)
    (Y : TangentSpace I p) (e : Basis ι ℝ (TangentSpace I p))
    (he : Observer.OrthoFrame (g p).toBilinForm e) :
    1/2 * (mvfderiv I D.metric.toSmoothMetric.scalar p Y - mvfderiv I (D.energy k) p Y) =
      ∑ i, ∑ l, k p (e i) (e l) * Optical.value
        (covariantDerivative b₀ H (ofFormField k) p) ![Y,e i,e l] := by
  letI := tangent_finite I p
  let K := ofFormField k
  let A := covAt b₀ H K p Y
  let t (i j : ι) := k p (e i) (e j)
  let d (i j : ι) := Optical.value (covariantDerivative b₀ H K p) ![Y,e i,e j]
  have hc : ∀ i j, components e 0 2 (K p) (Fin.elim0,![i,j]) = t i j := by
    intro i j
    unfold K
    rw [components_eq_evaluate,ofFormField,ofBilinear_apply]
    rfl
  have hd : ∀ i j, components e 0 2 A (Fin.elim0,![i,j]) = d i j := by
    intro i j
    unfold A
    rw [components_eq_evaluate,← covariantDerivative_insert]
    have hz : e.dualBasis ∘ (Fin.elim0 : Fin 0 → ι) = Fin.elim0 := Subsingleton.elim _ _
    rw [hz]
    change Optical.value _ _ = _
    have heq : e ∘ ![i,j] = ![e i,e j] := by funext a; fin_cases a <;> rfl
    rw [Optical.value_insert,heq]
    rfl
  have h₀ : ∀ i j, D.metric.flat p (e i) (e j) = if i = j then 1 else 0 := fun i j => he i j
  have hs := (D.scalar_regular.mdifferentiable (by simp)) p
  have ht := ((Optical.smooth_metricPair_on H D.open_set hk hk).contMDiffAt
    (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have heq : D.energy k = fun q => D.metric.toSmoothMetric.scalar q -
      metricPair (D.metric.flat q) 0 2 (K q) (K q) := by
    funext q
    rw [energy,Bochner.tensorNorm_sq]
  rw [heq,mvfderiv_fun_sub hs ht,sub_apply,sub_sub_cancel,
    Reduction.pairing_on H D.open_set hk hk hp Y]
  change 1/2 * (metricPair (D.metric.flat p) 0 2 A (K p) +
    metricPair (D.metric.flat p) 0 2 (K p) A) = ∑ i, ∑ l, t i l * d i l
  rw [metricPair_ortho h₀,metricPair_ortho h₀,Bochner.sum_rank_two,Bochner.sum_rank_two]
  simp only [hc,hd,mul_comm (d _ _) (t _ _)]
  ring

end Curvature.Initial.LocalLevels.Data
