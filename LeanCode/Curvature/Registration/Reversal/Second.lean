import Curvature.Registration.Physical

/-!
# Negating the normal on a fixed leaf

For `st:registration:reversal`, the ambient connection is unchanged.
Both the derivative of the normal components and the connection term
are linear under the change of sign. The identity map on the same
subtype realizes the transport of the leaf tensor.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)

namespace Reversal

open Hypersurface
open MaximalSlab (transferCharts transferManifold transferDiffeo)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    [FiniteDimensional ℝ E] [IsManifold I 1 M] (hg : SmoothMetric I g)

theorem second_neg (j : N → M) (Y : ∀ p : N, TangentSpace I (j p)) :
    secondForm S I hg j (fun p => -Y p) = -secondForm S I hg j Y := by
  funext p
  ext u v
  rw [secondForm_apply,Pi.neg_apply,neg_apply,neg_apply,secondForm_apply]
  have hD : derivativeAlong S I hg j (fun x => -Y x) p u =
      -derivativeAlong S I hg j Y p u := by
    let B (z : N) := chartD I (j p) (j z) (Y z)
    have he : (fun z => chartD I (j p) (j z) (-Y z)) = -B := by
      funext z
      exact map_neg _ _
    unfold derivativeAlong
    dsimp only
    rw [he,mfderiv_neg]
    simp only [ContinuousLinearMap.comp_apply,add_apply,neg_apply,map_neg]
    conv_rhs => rw [← map_neg, neg_add_rev, add_comm]
    rfl
  rw [hD,map_neg,neg_apply]

theorem transfer_second {L L' : M → Prop} (e : L = L')
    [ChartedSpace X (Subtype L')] [IsManifold S ∞ (Subtype L')]
    (Y : ∀ p : M, TangentSpace I p) :
    letI := transferCharts e
    letI := transferManifold e
    secondForm S I hg (Subtype.val : Subtype L → M) (fun p => -Y p.val) =
      -inducedField S S (transferDiffeo e) (secondForm S I hg
        (Subtype.val : Subtype L' → M) (fun p => Y p.val)) := by
  subst L
  rw [second_neg hg (Subtype.val : Subtype L' → M) (fun p => Y p.val)]
  apply congrArg Neg.neg
  funext p
  ext u v
  rw [inducedField_apply]
  change _ = secondForm S I hg (Subtype.val : Subtype L' → M) (fun p => Y p.val) p
    (mfderiv S S (id : Subtype L' → Subtype L') p u)
    (mfderiv S S (id : Subtype L' → Subtype L') p v)
  rw [mfderiv_id]
  rfl

end Reversal
end Curvature.Registration
