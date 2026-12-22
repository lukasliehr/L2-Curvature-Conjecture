import Curvature.Initial.Structure.NormalSlots
import Curvature.Initial.Structure.NormalDerivatives.Estimate

/-!
# Normal value slots of the differentiated second form

Differentiate each of the two vanishing slots by the metric
connection. Keeping the last argument arbitrary includes the
case where both value slots are normal.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.TrialCurvature

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : LocalLevels.Data g U u)
    {p : M}
open LocalLevels.Data.NormalDerivatives (secondDerivative)
open LocalLevels.Data (prescribed)

local notation "I" => 𝓘(ℝ,V)
local notation "N" => LocalLevels.normal g u
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

theorem normal_left (hp : p ∈ U) (v w : TangentSpace I p) :
    Tensor.evaluate Fin.elim0 ![v,N p,w] (secondDerivative D D.theta p) =
      -D.theta p (D.metric.vectorDerivative N p v) w := by
  obtain ⟨X,_,rfl⟩ := prescribed p v
  obtain ⟨Y,hY,rfl⟩ := prescribed p w
  have ho := D.open_set.inter (chartAt V p).open_source
  have hm : p ∈ U ∩ (chartAt V p).source := ⟨hp,mem_chart_source V p⟩
  have he : (fun q => D.theta q (N q) (Y q)) =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
    (D.open_set.eventually_mem hp).mono fun _ hq => D.theta_normal_left hq _
  have ha : act X (fun q => D.theta q (N q) (Y q)) p = 0 := by
    unfold act mvfderiv
    rw [he.mfderiv_eq,mfderiv_const]
    rfl
  rw [secondDerivative,D.theta_action X ho inter_subset_left hm
    (D.smooth_normal.mono inter_subset_left) (hY.mono inter_subset_right),
    ha,D.theta_normal_left hp,sub_zero,zero_sub]
  rfl

theorem normal_right (hp : p ∈ U) (v w : TangentSpace I p) :
    Tensor.evaluate Fin.elim0 ![v,w,N p] (secondDerivative D D.theta p) =
      -D.theta p (D.metric.vectorDerivative N p v) w := by
  obtain ⟨X,_,rfl⟩ := prescribed p v
  obtain ⟨Y,hY,rfl⟩ := prescribed p w
  have ho := D.open_set.inter (chartAt V p).open_source
  have hm : p ∈ U ∩ (chartAt V p).source := ⟨hp,mem_chart_source V p⟩
  have he : (fun q => D.theta q (Y q) (N q)) =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
    (D.open_set.eventually_mem hp).mono fun _ hq => D.theta_normal_right hq _
  have ha : act X (fun q => D.theta q (Y q) (N q)) p = 0 := by
    unfold act mvfderiv
    rw [he.mfderiv_eq,mfderiv_const]
    rfl
  rw [secondDerivative,D.theta_action X ho inter_subset_left hm
    (hY.mono inter_subset_right) (D.smooth_normal.mono inter_subset_left),
    ha,D.theta_normal_right hp,sub_zero,zero_sub,D.theta_symm hp]
  rfl

end Curvature.Initial.TrialCurvature
