import Curvature.Weighted.Elliptic.UniformLapse.Source
import Curvature.Weighted.Elliptic.MixedInverse.Control
import Curvature.Weighted.Elliptic.Potential

/-!
# The inverse between the central mixed spaces

In `st:fd016-2:lapse` the base operator is the central scalar
inverse with the physical source norm. Its restriction to the
graphs is determined uniquely by its equation. This also identifies
the representative of its inverse on the potential itself.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.JacobiData
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g k : BilinearField I M} {hg : IsRiemannian I g}
    (D : JacobiData M) {P : ℝ} {H : ℝ≥0∞}

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def graphInverseCost (P : ℝ) (H : ℝ≥0∞) := 1 + (1+H.toReal)*D.centralCost P + H.toReal

theorem graphInverseCost_one (P : ℝ) (H : ℝ≥0∞) : 1 ≤ D.graphInverseCost P H := by
  have hc := zero_lt_one.trans_le (D.centralCost_one P)
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)

namespace Member
variable {D} (h : D.Member hg k)

theorem weighted_base (hP : 1 ≤ P)
    (hB : h.atlas.centralYNorm (potential hg k) ≤ ENNReal.ofReal P)
    (y : h.atlas.Space 0 (-5/2)) :
    ‖(h.atlas.centralLinear h.mixed.potential).symm y‖ₑ ≤
      ENNReal.ofReal (D.centralCost P) * h.atlas.sourceGraph.size y := by
  have hc := h.central_bound hP h.mixed.potential h.potential_bound
    (le_self_add.trans hB) y
  have ht := ENNReal.ofReal_le_ofReal hc
  rw [ofReal_norm,ENNReal.ofReal_mul (zero_le_one.trans (D.centralCost_one P))] at ht
  exact ht.trans (mul_le_mul_right ENNReal.ofReal_toReal_le _)

set_option maxHeartbeats 1700000 in
theorem mixed_lift (hP : 1 ≤ P)
    (hB : h.atlas.centralYNorm (potential hg k) ≤ ENNReal.ofReal P)
    (hG : h.atlas.GraphEstimate (potential hg k) (-1/2) H) (hh : H < ⊤) :
    ∃ T : D.core.XSpace (-1/2) ≃L[ℝ] h.atlas.CentralSpace,
      (∀ x, h.atlas.centralRepr (T x) =ᵐ[h.atlas.μ] operator hg (potential hg k) (D.core.reprX x)) ∧
      (∀ y, ‖T.symm y‖ ≤ D.graphInverseCost P H * ‖y‖) ∧
      ∀ y, D.core.reprX (T.symm y) =ᵐ[h.atlas.μ]
        h.atlas.repr (h.atlas.inverse h.mixed.potential (h.atlas.centralRead y)) := by
  let A := h.atlas
  have hV := h.mixed.potential
  obtain ⟨K,hk,hf⟩ := h.atlas.sourceGraph_forward hV
  obtain ⟨T,ht,hb⟩ := MixedInverse.lift_equiv (A.mixedDomain (-1/2)) A.sourceGraph
    (A.centralLinear hV) hk ENNReal.ofReal_lt_top hh hf (h.weighted_base hP hB)
    (fun x => A.graph_extras hG x (A.centralLinear hV x) (A.J_repr hV x))
  rw [ENNReal.toReal_ofReal (zero_le_one.trans (D.centralCost_one P))] at hb
  refine ⟨T,fun x => (A.centralRead_repr (T x)).symm.trans ?_,fun y => (hb y).trans ?_,fun y => ?_⟩
  · have he := ht x
    exact (congrArg (fun u : A.Space 0 (-5/2) => A.repr u) he).eventuallyEq.trans (A.J_repr hV _)
  · exact mul_le_mul_of_nonneg_right
      (add_le_add (le_add_of_nonneg_left zero_le_one) le_rfl) (norm_nonneg y)
  · have he := ht (T.symm y)
    rw [T.apply_symm_apply] at he
    have hu := (A.centralLinear hV).symm_apply_eq.mpr he
    exact (congrArg (fun u : A.Space 2 (-1/2) => A.repr u) hu.symm).eventuallyEq

end Member
end Curvature.Weighted.Elliptic.JacobiData
