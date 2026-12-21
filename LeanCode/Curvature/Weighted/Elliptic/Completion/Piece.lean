import Curvature.Weighted.Elliptic.Completion.Piece.Gradient
import Curvature.Weighted.Elliptic.Measure
import Curvature.Green.Comparison

/-!
# Each chart piece is in the Euclidean homogeneous energy class

For `st:weighted-elliptic-a:AE-complete`, chart comparison transfers
the value in L⁶ and the differential in L². The derivative of the
cutoff has compact support and belongs to L³. Hölder therefore
controls the second term of the weak product rule.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Weighted.Elliptic

open Sobolev (classicalGradient HasWeakDeriv HasWeakGradient axis)
open Green (Covector entries)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]


namespace AtlasData

variable [MeasurableSpace M] [BorelSpace M] {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) {u : M → ℝ} {q : Covector M}

theorem chart_six (hu : MemLp u 6 A.μ) (i : A.Index) :
    MemLp ((A.chart i).target.indicator (u ∘ (A.chart i).symm)) 6 volume := by
  let c := A.chart i
  have he := ((A.comparison i).scalar hg (A.atlas i)
    c.open_source.measurableSet.nullMeasurableSet u 6).2
  rw [(A.chart i).image_source_eq_target] at he
  refine (memLp_indicator_iff_restrict c.open_target.measurableSet).mpr
    ⟨chart_measurable hg (A.atlas i) hu.1,he.trans_lt ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.restrict c.source).2

theorem chart_two (h : Green.WeakDifferential hg univ u q)
    (hq : MemLp (Green.covectorLength g q) 2 A.μ) (i : A.Index) :
    MemLp ((A.chart i).target.indicator (entries (A.chart i) q)) 2 volume := by
  let c := A.chart i
  have he := ((A.comparison i).covector_l2 hg (A.atlas i)
    c.open_source.measurableSet.nullMeasurableSet q).2
  rw [(A.chart i).image_source_eq_target] at he
  apply (memLp_indicator_iff_restrict c.open_target.measurableSet).mpr
  refine memLp_piLp_iff.mpr fun j =>
    ⟨h.differential.measurable c (A.atlas i) (subset_univ _) j,?_⟩
  refine (eLpNorm_mono (fun x => PiLp.norm_apply_le (entries c q x) j)).trans_lt
    (he.trans_lt ?_)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hq.restrict c.source).2

theorem energy_piece (hu : MemLp u 6 A.μ) (h : Green.WeakDifferential hg univ u q)
    (hq : MemLp (Green.covectorLength g q) 2 A.μ) (i : A.Index) :
    MemLp (A.scalarPiece u i) 6 volume ∧ MemLp (A.pieceGradient u q i) 2 volume ∧
      HasWeakGradient ⊤ (A.scalarPiece u i) (A.pieceGradient u q i) := by
  have h₆ := A.chart_six hu i
  have h₂ := A.chart_two h hq i
  have hc := A.energyCutoff_bound i
  refine ⟨?_,?_,A.piece_weak h i⟩
  · rw [A.scalarPiece_eq u i]
    exact h₆.smul hc
  · letI : ENNReal.HolderTriple 6 3 2 :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
    exact (h₂.smul hc).add ((A.energyCutoff_three i).smul h₆)

end AtlasData
end Curvature.Weighted.Elliptic
