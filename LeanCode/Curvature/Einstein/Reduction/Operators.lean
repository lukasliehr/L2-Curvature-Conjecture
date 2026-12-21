import Curvature.Einstein.Reduction.Rows
import Curvature.Einstein.IterationSetting.Speed
import Curvature.Einstein.CoefficientFunction

/-!
# The derivative blocks and their principal coefficients

The inclusion of the four derivative rows is isometric. Compress the
five-row operators by that inclusion to preserve both order constants
from `st:einstein-b:setting`.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Reduction

def domain : Set E := decode ⁻¹' admissible

def A₀ (z : E) : Op := inject.adjoint.comp ((Frozen.A₀ 10 (decode z).val).comp inject)

def A (z : E) (j : Fin 3) : Op := inject.adjoint.comp ((Frozen.A 10 (decode z).val j).comp inject)

def P (z : E) (j : Fin 3) : Op := (A₀ z).inverse.comp (A z j)

theorem domain_open : IsOpen domain := isOpen_admissible.preimage decode.continuous

theorem mem_domain {L : Region} {z : E} (hz : decode z ∈ L.carrier) : z ∈ domain :=
  L.subset hz

theorem A₀_symm (z : E) : IsSelfAdjoint (A₀ z) :=
  (Frozen.A₀_selfAdjoint 10 (symm (decode z))).adjoint_conj inject

theorem A_symm (z : E) (j : Fin 3) : IsSelfAdjoint (A z j) :=
  (Frozen.A_selfAdjoint 10 _ j).adjoint_conj inject

theorem inject_adjoint (U : State) : inject.adjoint (inject U) = U := by
  apply ext_inner_right ℝ
  intro V
  rw [ContinuousLinearMap.adjoint_inner_left,inject_inner]

theorem time_form (z : E) (U V : State) :
    ⟪U,A₀ z V⟫ = ⟪inject U,Frozen.A₀ 10 (decode z).val (inject V)⟫ :=
  ContinuousLinearMap.adjoint_inner_right inject U (Frozen.A₀ 10 (decode z).val (inject V))

theorem space_form (z : E) (j : Fin 3) (U V : State) :
    ⟪U,A z j V⟫ = ⟪inject U,Frozen.A 10 (decode z).val j (inject V)⟫ :=
  ContinuousLinearMap.adjoint_inner_right inject U (Frozen.A 10 (decode z).val j (inject V))

theorem bounds {L : Region} {z : E} (hz : decode z ∈ L.carrier) (U : State) :
    L.timeLower * ‖U‖^2 ≤ ⟪U,A₀ z U⟫ ∧ ⟪U,A₀ z U⟫ ≤ L.timeUpper * ‖U‖^2 := by
  have H := L.time_bounds hz 10 (inject U)
  rwa [inject_norm,← time_form] at H

theorem speed_bound {L : Region} {z : E} (hz : decode z ∈ L.carrier)
    (w : Wave.Eucl 3) (hw : ‖w‖ = 1) (U : State) :
    |∑ j, w j * ⟪U,A z j U⟫| ≤ L.speed * ⟪U,A₀ z U⟫ := by
  simp_rw [space_form,time_form]
  exact L.speed_bound hz 10 w hw (inject U)

theorem invertible {z : E} (hz : z ∈ domain) : (A₀ z).IsInvertible := by
  have hi : Function.Injective (A₀ z).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro U hU
    by_contra hn
    have H := (Frozen.time_bounds 10 (decode z) (inject U)).1
    rw [inject_norm,← time_form,show A₀ z U = 0 from hU,inner_zero_right] at H
    exact (mul_pos (Frozen.leastTime_pos hz) (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge H
  exact ⟨(LinearEquiv.ofInjectiveEndo (A₀ z).toLinearMap hi).toContinuousLinearEquiv,rfl⟩

theorem A₀_P {z : E} (hz : z ∈ domain) (j : Fin 3) (U : State) :
    A₀ z (P z j U) = A z j U := (invertible hz).self_apply_inverse _

theorem decode_smooth : ContDiff ℝ ∞ (fun z => (decode z).val) :=
  (selfAdjoint.submodule ℝ (Mat 4)).subtypeL.contDiff.comp decode.contDiff

theorem A₀_smooth : ContDiffOn ℝ ∞ A₀ domain := by
  have H := (Frozen.A₀_smooth 10).comp decode_smooth.contDiffOn
    (show MapsTo (fun z => (decode z).val) domain {z | IsUnit z} from fun _ hz => hz.1)
  exact (contDiffOn_const (c := inject.adjoint)).clm_comp (H.clm_comp contDiffOn_const)

theorem A_smooth (j : Fin 3) : ContDiffOn ℝ ∞ (fun z => A z j) domain := by
  have H := (Frozen.A_smooth 10 j).comp decode_smooth.contDiffOn
    (show MapsTo (fun z => (decode z).val) domain {z | IsUnit z} from fun _ hz => hz.1)
  exact (contDiffOn_const (c := inject.adjoint)).clm_comp (H.clm_comp contDiffOn_const)

theorem inverse_smooth : ContDiffOn ℝ ∞ (fun z => (A₀ z).inverse) domain := by
  apply domain_open.contDiffOn_iff.mpr
  intro z hz
  exact (invertible hz).contDiffAt_map_inverse.comp z
    (A₀_smooth.contDiffAt (domain_open.mem_nhds hz))

theorem P_smooth (j : Fin 3) : ContDiffOn ℝ ∞ (fun z => P z j) domain :=
  inverse_smooth.clm_comp (A_smooth j)

end Curvature.Einstein.Reduction
