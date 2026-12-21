import Curvature.Initial.Structure.Commutator.Lapse

/-!
# Differentiating the transport deformation tensor and its trace

For Lemma 53.7 (`st:PI-regx:Na-equation`) differentiate the ambient form
B = aθ before restricting the slots. Its ambient trace agrees with c
on the entire open set, so its derivative can be taken in any frame.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Tensor

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
local notation "a" => lapse g u
local notation "∇₀" => covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

private theorem twoSlots_B (p : M) (Y Z : TangentSpace I p) :
    twoSlots (ofFormField D.B) p Y Z = a p * twoSlots (ofFormField D.theta) p Y Z := by
  letI := tangent_finite I p
  exact (Optical.bilinear_ofBilinear (D.B p).toBilinForm Y Z).trans
    (congrArg (a p * ·) (Optical.bilinear_ofBilinear (D.theta p).toBilinForm Y Z).symm)

theorem derivative_B_product (hp : p ∈ U) (X Y Z : TangentSpace I p) :
    evaluate Fin.elim0 ![X,Y,Z] (∇₀ (ofFormField D.B) p) =
      mvfderiv I a p X * D.theta p Y Z +
        a p * evaluate Fin.elim0 ![X,Y,Z] (∇₀ (ofFormField D.theta) p) := by
  obtain ⟨Y,hY,rfl⟩ := prescribed p Y
  obtain ⟨Z,hZ,rfl⟩ := prescribed p Z
  have ho := D.open_set.inter (chartAt V p).open_source
  have hm : p ∈ U ∩ (chartAt V p).source := ⟨hp,mem_chart_source V p⟩
  have hy : SmoothOn Y (U ∩ (chartAt V p).source) := hY.mono inter_subset_right
  have hz : SmoothOn Z (U ∩ (chartAt V p).source) := hZ.mono inter_subset_right
  have ht := Optical.regular_mono (D.smooth_theta (finBasis ℝ V))
    (show U ∩ (chartAt V p).source ⊆ U from inter_subset_left)
  have hs := ((smooth_test_pair ho ht hy hz).contMDiffAt (ho.mem_nhds hm)).mdifferentiableAt
    (by simp)
  have ha := (D.smooth_lapse.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have he : twoSlots (ofFormField D.theta) p (Y p) (Z p) = D.theta p (Y p) (Z p) :=
    letI := tangent_finite I p
    Optical.bilinear_ofBilinear _ _ _
  rw [D.derivative_twoSlots ho hm (Optical.regular_mono D.smooth_B inter_subset_left) hy hz,
    D.derivative_twoSlots ho hm ht hy hz]
  simp only [D.twoSlots_B]
  rw [mvfderiv_fun_mul ha hs,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,he]
  ring

open Tensor.WeightedContractions

private theorem c_tensor (p : M) :
    D.c p = scalarEquiv _ (tracePair (D.metric.flat p) (ofFormField D.B p)) := by
  letI := tangent_finite I p
  rw [← D.B_trace,tensor_trace D.metric]
  apply congrArg (LinearMap.trace ℝ _)
  ext X
  apply (D.metric.flat p).injective
  change D.metric.flat p (D.raisedB p X) =
    D.metric.flat p ((D.metric.flat p).symm (Optical.bilinear (ofFormField D.B p) X))
  rw [LinearEquiv.apply_symm_apply]
  ext Y
  exact (D.raisedB_lower p X Y).trans
    (Optical.bilinear_ofBilinear (D.B p).toBilinForm X Y).symm

theorem derivative_c_frame (hp : p ∈ U) (X : TangentSpace I p)
    (e : Basis (Fin 3) ℝ (TangentSpace I p)) (he : Observer.OrthoFrame (g p).toBilinForm e) :
    mvfderiv I D.c p X = ∑ i, evaluate Fin.elim0 ![X,e i,e i] (∇₀ (ofFormField D.B) p) := by
  letI := tangent_finite I p
  obtain ⟨Y,_,rfl⟩ := prescribed p X
  let A := covAlong (finBasis ℝ V) D.metric.toSmoothMetric Y (ofFormField D.B) p
  have hs := D.metric.toSmoothMetric.smooth_raiseSlot (finBasis ℝ V) 0 (0 : Fin 1).succ
    D.smooth_B
  have H := covAlong_scalar_value D.metric.toSmoothMetric Y D.open_set hp (hs.contract 0 0)
  rw [covAlong_contract D.metric.toSmoothMetric _ D.open_set hp hs,
    covAlong_raiseSlot D.metric.toSmoothMetric _ D.open_set hp D.smooth_B] at H
  have hd : mvfderiv I D.c p (Y p) = scalarEquiv _ (tracePair (D.metric.flat p) A) := by
    rw [funext D.c_tensor]
    exact H.symm
  rw [hd,tensor_trace D.metric,LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (he.coord _ i).symm.trans ((D.metric.sharp_apply (Optical.bilinear A (e i))
    (e i)).trans ((Optical.bilinear_apply _ _ _).trans ?_))
  unfold A
  rw [covAlong,← covariantDerivative_insert,Optical.value_insert]
  rfl

end Curvature.Initial.LocalLevels.Data
