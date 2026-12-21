import Curvature.Measure.Coarea.Background.Volume

/-!
# An open Cartesian cube in dimension three

Lemma `st:xb-062:open-cube-volume`. Both the Borel measure
and its completion give the same finite value.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Initial

def openCube (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :=
  {y : EuclideanSpace ℝ (Fin 3) | ∀ i, x i - r < y i ∧ y i < x i + r}

theorem openCube_open (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : IsOpen (openCube x r) := by
  simp only [openCube,setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

theorem cube_volume (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    volume (openCube x r) = ENNReal.ofReal ((2*r)^3) := by
  have he := Coarea.open_box_volume (fun i => x i-r) (fun i => x i+r)
  have hc (i : Fin 3) : x i+r-(x i-r) = 2*r := by ring
  simpa only [openCube,hc,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity : 0 ≤ 2*r)] using he

theorem cube_volume_completed (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    μ.completion (openCube x r) = ENNReal.ofReal ((2*r)^3) ∧
      (μ.completion (openCube x r)).toReal = (2*r)^3 :=
  ⟨cube_volume x hr,(congrArg ENNReal.toReal (cube_volume x hr)).trans
    (ENNReal.toReal_ofReal (by positivity))⟩

end Curvature.Initial
