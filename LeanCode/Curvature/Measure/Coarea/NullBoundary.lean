import Curvature.Measure.Coarea.NullBoundary.Density

/-!
# Uniqueness of the optical boundary measure

Proposition 30.23(ii) (`sc:coarea:null-measures`). On each adapted
chart the metric boundary density agrees with the lapse-weighted area
density at every point. A countable subcover identifies the Borel
measures globally, without assuming that any level is nonempty.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea.NullSetting

open SpacetimeChart

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    [IsManifold I ∞ M]
local notation "R" => (𝓡∂ 3)
variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (ho : h.Optical) (s : ℝ)

/-- The chart formula for the boundary measure directly on the sheet. -/
theorem boundary_local [Nonempty (Sheet u s)] (X : SpacetimeChart I J t u h.spacetimeSplit)
    (F : Sheet u s → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ q in (X.levelMap s).target, F q ∂h.boundaryMeasure ho s) =
      ∫⁻ w in (X.levelMap s).source, F ((X.levelMap s).toFun w) *
        ENNReal.ofReal (h.n ((X.levelMap s).toFun w).val *
          X.Jarea g (insertLabel h.spacetimeSplit s w)) := by
  letI := (h.atlas s).charted
  letI := (h.atlas s).manifold
  letI : SecondCountableTopology (Sheet u s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let C := X.levelCoordinates s (h.atlas s)
  refine ((h.boundarySurface ho s).lintegral_patch (h.normalized s) C hf).trans ?_
  apply setLIntegral_congr_fun C.source_measurable
  intro w hw
  exact congrArg (fun r => F ((X.levelMap s).toFun w) * ENNReal.ofReal r)
    (h.boundary_density ho s X hw)

/-- The chart hypothesis is needed only for a nonempty sheet. -/
theorem eq_boundary_measure {μ : Measure (Sheet u s)}
    (hloc : ∀ [Nonempty (Sheet u s)] (X : SpacetimeChart I J t u h.spacetimeSplit)
      (F : Sheet u s → ℝ≥0∞), Measurable F →
        (∫⁻ q in (X.levelMap s).target, F q ∂μ) =
          ∫⁻ w in (X.levelMap s).source, F ((X.levelMap s).toFun w) *
            ENNReal.ofReal (h.n ((X.levelMap s).toFun w).val *
              X.Jarea g (insertLabel h.spacetimeSplit s w))) :
    μ = h.boundaryMeasure ho s := by
  rcases isEmpty_or_nonempty (Sheet u s) with hempty|hne
  · exact Subsingleton.elim _ _
  letI : SecondCountableTopology (Sheet u s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let U (X : SpacetimeChart I J t u h.spacetimeSplit) := (X.levelMap s).target
  have hopen (X) : IsOpen (U X) := X.target_open.preimage continuous_subtype_val
  have hcover : ⋃ X, U X = univ := by
    refine iUnion_eq_univ_iff.mpr fun p => ?_
    obtain ⟨X,hx⟩ := h.adapted h.spacetimeSplit p.val
    exact ⟨X,hx⟩
  apply measure_ext_of_open_cover hopen hcover
  intro X A hA hsub
  have he : μ.restrict (U X) = (h.boundaryMeasure ho s).restrict (U X) :=
    Measure.ext_of_lintegral _ fun F hf =>
      (hloc X F hf).trans (h.boundary_local ho s X F hf).symm
  have H := congrArg (fun m : Measure (Sheet u s) => m A) he
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,inter_eq_self_of_subset_left hsub] at H
  exact H

end Curvature.Coarea.NullSetting
