import Curvature.Exterior.Column.Ambient.Basic
import Curvature.Initial.Continuity.Frame

/-!
# Clock and normal for the extended Cartesian column

For `st:fd094-1:comparison` use the positive extension to construct a
Lorentz metric on all of the ambient model. Its real time coordinate
has velocity the first coordinate vector. The extension need not be
vacuum outside the physical slab.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector Sym point)
open Einstein.BottomConstraints (NormalExtension ambient ambient_apply ambient_spatial)
open Sobolev (axis)
local notation "D₄" => 𝓘(ℝ,X)

variable {S : ℝ} {n : X → ℝ} {g : X → Sym 3} (A : NormalExtension S univ n g)
    (ha : A.V = univ)

include ha

theorem full_metric : Chart.IsMetricOn (ambient A.N A.G) univ :=
  ha ▸ A.metric

theorem smooth_metric : SmoothMetric D₄ (ambientMetric A) :=
  Temporal.Interior.smooth (full_metric A ha)

theorem positive (z : X) : 0 < A.N z := A.positive z (ha.ge (mem_univ _))

omit ha in
private def frame (A : NormalExtension S univ n g) (z : X) : Fin 4 → X :=
  Fin.cases (Einstein.BottomConstraints.normal A.N z)
    (fun i => point 0 (Initial.Continuity.frame (A.G z).val i))

private theorem frame_gram (z : X) (i j : Fin 4) :
    ambient A.N A.G z (frame A z i) (frame A z j) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact Einstein.BottomConstraints.normal_unit A.G (positive A ha z)
  · rename_i j
    rw [if_neg (Ne.symm (Fin.succ_ne_zero j))]
    exact Einstein.BottomConstraints.normal_orthogonal _ _ _ _
  · rename_i i
    rw [if_neg (Fin.succ_ne_zero i),(full_metric A ha).symm z (mem_univ z)]
    exact Einstein.BottomConstraints.normal_orthogonal _ _ _ _
  · have hp := A.definite z (ha.ge (mem_univ _))
    simp only [frame,Fin.cases_succ,ambient_spatial,Initial.Continuity.frame,
      Initial.Continuity.frame_pairing hp,Fin.succ_inj,Fin.succ_ne_zero,if_false]
    simp [axis,EuclideanSpace.inner_single_right,eq_comm]

theorem lorentzian : IsLorentzian D₄ (ambientMetric A) := by
  refine ⟨smooth_metric A ha,by simp [X,Sobolev.Domain],fun z => ?_⟩
  have hi : LinearIndependent ℝ (frame A z) := by
    refine Fintype.linearIndependent_iff.mpr fun a he i => ?_
    have h := congrArg (ambient A.N A.G z (frame A z i)) he
    simp only [map_sum,map_smul,smul_eq_mul,frame_gram A ha,mul_ite,mul_zero,
      Fintype.sum_ite_eq,map_zero] at h
    split_ifs at h <;> simpa using h
  let b := basisOfLinearIndependentOfCardEqFinrank hi finrank_euclideanSpace.symm
  have hb : ⇑b = frame A z := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let e := finCongr (show 4 = finrank ℝ X by simp [X,Sobolev.Domain])
  refine ⟨b.reindex e,fun i j => ?_⟩
  change ambient A.N A.G z ((b.reindex e) i) ((b.reindex e) j) = _
  rw [Basis.reindex_apply,Basis.reindex_apply,hb]
  have he : e 0 = ⟨0,by simp [X,Sobolev.Domain]⟩ := rfl
  simp only [frame_gram A ha,e.symm.injective.eq_iff,Equiv.symm_apply_eq,he]

theorem gradient_eq (z : X) :
    gradient D₄ (ambientMetric A) clock z = (-(A.N z ^ 2)⁻¹) • (axis 0 : X) := by
  apply (smooth_metric A ha).nondegenerate
  apply ContinuousLinearMap.ext
  intro v
  rw [(smooth_metric A ha).gradient_pairing]
  have ht (w : X) : ambient A.N A.G z (axis 0) w = -(A.N z)^2 * w 0 := by
    rw [← Einstein.spacetime_time,Einstein.spacetime_apply]
    simp [ambient_apply]
  change mvfderiv D₄ clock z v = ambient A.N A.G z ((-(A.N z ^ 2)⁻¹) • axis 0) v
  rw [clock_derivative,map_smul,smul_apply,ht,smul_eq_mul]
  have := positive A ha z
  field_simp

theorem clock_square (z : X) :
    clockSquare D₄ (ambientMetric A) clock z = -(A.N z ^ 2)⁻¹ := by
  rw [clockSquare,(smooth_metric A ha).gradient_pairing,gradient_eq A ha,clock_derivative]
  simp [axis]

theorem timelike (z : X) : clockSquare D₄ (ambientMetric A) clock z < 0 := by
  rw [clock_square A ha]
  have := positive A ha z
  exact neg_neg_of_pos (by positivity)

theorem lapse_eq (z : X) : lapse D₄ (ambientMetric A) clock z = A.N z := by
  rw [lapse,clock_square A ha,neg_neg,← inv_pow,
    Real.sqrt_sq (inv_pos.mpr (positive A ha z)).le,inv_inv]

theorem normal_eq (z : X) :
    normal D₄ (ambientMetric A) clock z = Einstein.BottomConstraints.normal A.N z := by
  rw [normal,lapse_eq A ha,gradient_eq A ha,Einstein.BottomConstraints.normal]
  change (-A.N z) • ((-(A.N z ^ 2)⁻¹) • (axis 0 : X)) = _
  rw [smul_smul]
  have := positive A ha z
  congr 1
  field_simp

theorem velocity_eq (z : X) : normalVelocity D₄ (ambientMetric A) clock z = (axis 0 : X) := by
  rw [normalVelocity,lapse_eq A ha,normal_eq A ha]
  exact smul_inv_smul₀ (positive A ha z).ne' _

end Curvature.Exterior.Column
