import Curvature.Exterior.Column.Ambient.Extension
import Curvature.Exterior.Column.Ambient.Space

/-!
# Vertical normal parametrization of the ambient column

Step 2 of `st:fd094-1:comparison`. The real time coordinate has
normal velocity equal to the first coordinate vector. Its inverse
label is the spatial projection, unchanged by the time cut.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector Sym point spacetime spacePart)
open Einstein.BottomConstraints (NormalExtension)
open Sobolev (axis)

local notation "D₄" => 𝓘(ℝ,X)
local notation "S₃" => 𝓘(ℝ,SpatialVector)

theorem labels_time (t : ℝ) (x : SpatialVector) :
    HasDerivAt (fun r => labels (r,x)) (axis 0) t := by
  have h := spacetime.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  rw [show spacetime.toContinuousLinearMap (1,0) = axis 0 from Einstein.spacetime_time] at h
  exact h

private theorem regular {χ : OpenPartialHomeomorph SpatialVector SpatialVector}
    (hχ : χ ∈ maximalAtlas S₃ ∞ SpatialVector) (a : X) :
    Parameter.OnBoxes (Temporal.region D₄ times labels χ a)
      (extChartAt D₄ a ∘ Temporal.inLabels labels χ) := by
  have he : Temporal.region D₄ times labels χ a = univ ×ˢ χ.target := by
    rw [Temporal.region,extChartAt_model_space_eq_id]
    exact inter_univ _
  have hi : ContDiffOn ℝ ∞ χ.symm χ.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
  rw [he,extChartAt_model_space_eq_id]
  apply Parameter.OnBoxes.of_smooth (isOpen_univ.prod χ.open_target)
  exact spacetime.contDiff.comp_contDiffOn
    (contDiffOn_fst.prodMk (hi.comp contDiffOn_snd fun _ hz => hz.2))

variable {S : ℝ} {n : X → ℝ} {g : X → Sym 3} (A : NormalExtension S univ n g)
    (ha : A.V = univ)

include ha in
theorem param : Temporal.Parametrization D₄ (ambientMetric A) times clock labels := by
  refine ⟨?_,?_,fun _ _ _ => rfl,fun t _ => (point_smooth t).contMDiff,
    fun t _ => point_immersion t,fun _ hχ => regular hχ,?_⟩
  · exact spacetime.toHomeomorph.isEmbedding.comp
      (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id)
  · intro z
    exact ⟨(⟨z 0,mem_univ _⟩,spacePart z),Einstein.point_spacePart z⟩
  · intro t _ x a _
    rw [velocity_eq A ha,Temporal.Interior.chartD_apply,extChartAt_model_space_eq_id]
    exact (labels_time t x).hasDerivWithinAt

theorem label_eq (z : X) : (param A ha).label z = spacePart z := by
  let P := (param A ha).homeo
  have hm : P (⟨z 0,mem_univ _⟩,spacePart z) = z := Einstein.point_spacePart z
  have he := congrArg P.symm hm
  rw [P.symm_apply_apply] at he
  exact congrArg Prod.snd he.symm

end Curvature.Exterior.Column
