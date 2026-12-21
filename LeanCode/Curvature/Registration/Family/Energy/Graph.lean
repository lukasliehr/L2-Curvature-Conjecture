import Curvature.Registration.Family.Energy.Source

/-!
# Full induced graph gradient on the strip

For `st:fm195-2:strip-energy`, the ambient spatial square at the graph
normal is exactly the squared length of the gradient of the restriction,
computed with the induced graph metric. Equality of the norms does not
require integrability over the whole open graph.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Energy
open Bel ScalarRegion

variable {R : CutData} {x : ChartSpace} {K : Type*}

def graphForm (R : CutData) (x : ChartSpace) :=
  pullForm (column (fderiv ℝ R.h x)) (R.g (R.graph x))

theorem graphForm_pos (hx : x ∈ R.B) {v : ChartSpace} (hv : v ≠ 0) :
    0 < graphForm R x v v :=
  R.ortho_positive (R.graph_sub hx) (R.graph_unit x hx) (R.graph_ortho x hx v)
    ((map_ne_zero_iff _ (column_injective _)).mpr hv)

theorem graphForm_invertible (hx : x ∈ R.B) : (graphForm R x).IsInvertible := by
  apply Chart.Form.invertible_of_injective
  intro u v he
  apply sub_eq_zero.mp
  by_contra hn
  have hh := graphForm_pos hx hn
  rw [map_sub (graphForm R x),he,sub_self,zero_apply] at hh
  exact lt_irrefl _ hh

def graphGradient (Z : Field R K) (m : K) (x : ChartSpace) :=
  (graphForm R x).inverse (fderiv ℝ (Z.z m ∘ R.graph) x)

theorem graphGradient_push (Z : Field R K) (m : K) (hx : x ∈ R.B) :
    column (fderiv ℝ R.h x) (graphGradient Z m x) =
      (R.g (R.graph x)).inverse (Z.d m (R.graph x)) +
        Z.d m (R.graph x) (R.T₀ x) • R.T₀ x := by
  let G := R.g (R.graph x)
  let A := Z.d m (R.graph x)
  let N := R.T₀ x
  let P := column (fderiv ℝ R.h x)
  have he : G (G.inverse A) = A := (R.invertible (R.graph_sub hx)).self_apply_inverse _
  have hn : G N (G.inverse A + A N • N) = 0 := by
    have hu : G N N = -1 := R.graph_unit x hx
    have hs : G N (G.inverse A) = G (G.inverse A) N := R.symm (R.graph_sub hx) _ _
    rw [map_add,map_smul,hs,he,hu,smul_eq_mul,mul_neg_one,add_neg_cancel]
  obtain ⟨v,hv⟩ := (R.tangent_iff (R.graph_sub hx) (R.graph_unit _ hx) (R.graph_future _ hx)
    (R.graph_ortho _ hx) _).mp hn
  have hd : graphForm R x v = fderiv ℝ (Z.z m ∘ R.graph) x := by
    refine ContinuousLinearMap.ext fun w => ?_
    change G (P v) (P w) = _
    have hv' : P v = G.inverse A + A N • N := hv
    have ho : G N (P w) = 0 := R.graph_ortho _ hx w
    rw [hv',map_add,map_smul,add_apply,smul_apply,he,ho,smul_zero,add_zero,Z.graph_tangent hx]
  rw [graphGradient,← hd,(graphForm_invertible hx).inverse_apply_self]
  exact hv

theorem graphGradient_square (Z : Field R K) (m : K) (hx : x ∈ R.B) :
    graphForm R x (graphGradient Z m x) (graphGradient Z m x) =
      tangentSq (R.g (R.graph x)) (R.T₀ x) (Z.d m (R.graph x)) := by
  have he := (graphForm_invertible hx).self_apply_inverse
    (fderiv ℝ (Z.z m ∘ R.graph) x)
  rw [show graphForm R x (graphGradient Z m x) = _ from he,Z.graph_tangent hx,
    graphGradient_push Z m hx,map_add,map_smul,smul_eq_mul,tangentSq,sq]

variable [Fintype K]

theorem full_graph_input (Z : Field R K) :
    Z.fullI = ScalarRegion.Energy.rootSize R.graphVolume Z.values +
      ScalarRegion.Energy.rootSize R.graphVolume
        (fun x => ∑ m, graphForm R x (graphGradient Z m x) (graphGradient Z m x)) +
      ScalarRegion.Energy.rootSize R.graphVolume Z.transverse := by
  unfold Field.fullI
  congr 2
  have hs : ∀ᵐ x ∂R.graphVolume, x ∈ R.B :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet)
  apply eLpNorm_congr_ae
  filter_upwards [hs] with x hx
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun m _ => (graphGradient_square Z m hx).symm)

end Curvature.Registration.Family.Energy
