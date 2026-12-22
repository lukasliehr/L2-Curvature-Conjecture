import Curvature.Exterior.GraphFields.Normal.Formula
import Curvature.Exterior.GraphJets.Differentiated.Hessian

/-!
# The second form as a linear function of the differentiated data

For `st:fd094-1:graph-fields`, lower the Christoffel symbol against
the normal before estimating. The Koszul formula then uses the first
model derivative only once. The other term uses the spatial Hessian
of the height defect, equal to that of the height.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphFields.Second

open Einstein (X Mat SpatialVector metric)
open GraphJets (Q₁ state slope u second_pair model_metric graph_regular tangent_eq)
open GraphJets.Coefficients (State Jet)
open GraphBounds (tangent)
open RicciCoordinates (form coord)
open Extension.Ball.Density (D₂)
open Interior.Cutoff (Array₂)
open Interior (O)
open Sobolev (axis)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

abbrev Data := Array₂ × Jet

def formula (P : State) : Chart.Lin Data (Mat 3) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Q => Matrix.of fun i k =>
      form P.1 (Normal.normal P) (axis 0) * Q.1 i k +
        Chart.koszul Q.2 (tangent P.2 i) (tangent P.2 k) (Normal.normal P)
    map_add' := by
      intro A B
      ext i k
      simp only [Matrix.of_apply,Matrix.add_apply,Prod.fst_add,Prod.snd_add,
        PiLp.add_apply,Chart.koszul_apply,add_apply]
      ring
    map_smul' := by
      intro a A
      ext i k
      simp only [Matrix.of_apply,Matrix.smul_apply,Prod.smul_fst,Prod.smul_snd,
        PiLp.smul_apply,Chart.koszul_apply,smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }

theorem formula_apply (P : State) (Q : Data) (i k : Fin 3) :
    formula P Q i k = form P.1 (Normal.normal P) (axis 0) * Q.1 i k +
      Chart.koszul Q.2 (tangent P.2 i) (tangent P.2 k) (Normal.normal P) := rfl

private theorem slot_smooth (i : Fin 3) :
    ContDiff ℝ ∞ (fun P : State => tangent P.2 i) :=
  contDiff_const.add (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).smul
    contDiff_const)

private theorem time_smooth :
    ContDiffOn ℝ ∞ (fun P : State => form P.1 (Normal.normal P) (axis 0)) Normal.U := by
  have he : ContDiff ℝ ∞ (fun P : State => form P.1) := by
    refine contDiff_clm_apply_iff.mpr fun x => contDiff_clm_apply_iff.mpr fun y => ?_
    simp only [RicciCoordinates.form_apply]
    exact ContDiff.sum fun i _ => ContDiff.sum fun k _ =>
      ((coord i k).contDiff.comp contDiff_fst).mul contDiff_const
  exact (he.contDiffOn.clm_apply Normal.smooth).clm_apply contDiffOn_const

theorem smooth : ContDiffOn ℝ ∞ formula Normal.U := by
  refine (contDiffOn_clm_apply (𝕜 := ℝ) (E := Data) (F := Mat 3)
    (f := formula) (s := Normal.U) (n := ∞)).mpr fun Q => ?_
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat 3 := LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  refine L.contDiff.comp_contDiffOn (f := fun P : State => fun i k => formula P Q i k)
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun k => ?_)
  simp only [formula_apply]
  exact (time_smooth.mul contDiffOn_const).add
    ((((Chart.koszul Q.2).contDiff.comp (slot_smooth i)).clm_apply
      (slot_smooth k)).contDiffOn.clm_apply Normal.smooth)

variable {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}

theorem actual (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8)) :
    d.graphSecond Y t z = formula (state d Y t z) (D₂ (u d Y t) z,Q₁ d Y t z) := by
  have hm := model_metric d
  have hg := graph_regular h ht hz
  ext i k
  rw [formula_apply,second_pair h ht hz,map_add,map_smul,smul_eq_mul,
    hm.symm _ hg _ (Chart.christoffel _ _ _ _),Chart.christoffel_apply,
    (hm.invertible _ hg).self_apply_inverse,Normal.actual h ht hz,
    ← tangent_eq,← tangent_eq,mul_comm (D₂ _ _ _ _)]
  rfl

end Curvature.Exterior.GraphFields.Second
