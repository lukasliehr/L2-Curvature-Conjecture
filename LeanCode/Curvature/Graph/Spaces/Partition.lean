import Curvature.Weighted.Elliptic.Measure

/-!
# Scalar classes on a common auxiliary atlas

In `st:fd030-3:spaces`, chart a.e. equality on any finite smooth
cover detects the same scalar classes for every smooth metric.
The X norm is fixed by the core atlas. Only the L⁴ summand of
the Y norm uses a measure specific to a member.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Graph.Spaces
open Weighted (X ordered hessian hessian_eq_ordered)
open Weighted.Elliptic (CoreAtlas AtlasData chart_ae)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g g' : BilinearField I M} {hg : IsRiemannian I g} {hg' : IsRiemannian I g'}

theorem ae_cover (hg : IsRiemannian I g) {ι : Type*} [Countable ι]
    (c : ι → OpenPartialHomeomorph M X) (hc : ∀ i, c i ∈ maximalAtlas I ∞ M)
    (hu : ⋃ i, (c i).source = univ) (P : M → Prop) :
    (∀ᵐ x ∂Harmonic.volumeMeasure hg, P x) ↔
      ∀ i, ∀ᵐ y ∂volume.restrict (c i).target, P ((c i).symm y) := by
  constructor
  · intro h i
    exact (chart_ae hg (hc i)).mp (ae_restrict_of_ae h)
  · intro h
    have H := (ae_restrict_iUnion_iff (μ := Harmonic.volumeMeasure hg)
      (fun i => (c i).source) P).mpr fun i => (chart_ae hg (hc i)).mpr (h i)
    rwa [hu,Measure.restrict_univ] at H

theorem scalar_classes (hg : IsRiemannian I g) (hg' : IsRiemannian I g')
    (u v : M → ℝ) :
    u =ᵐ[Harmonic.volumeMeasure hg] v ↔ u =ᵐ[Harmonic.volumeMeasure hg'] v := by
  obtain ⟨t,ht,he⟩ := isOpen_iUnion_countable (fun p : M => (chartAt X p).source)
    (fun p => (chartAt X p).open_source)
  let c (p : t) := chartAt X p.val
  have hc : ∀ p : t, c p ∈ maximalAtlas I ∞ M := fun _ => chart_mem_maximalAtlas _
  have hu : ⋃ p : t, (c p).source = univ := by
    rw [← biUnion_eq_iUnion t (fun p _ => (chartAt X p).source),he]
    exact iUnion_eq_univ_iff.mpr fun p => ⟨p,mem_chart_source X p⟩
  letI : Countable t := ht.to_subtype
  exact (ae_cover hg c hc hu (fun x => u x = v x)).trans
    (ae_cover hg' c hc hu (fun x => u x = v x)).symm

variable [ConnectedSpace M] [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] in
theorem xNorm_ordered (A : CoreAtlas M) (δ : ℝ) (u : M → ℝ) :
    A.xNorm δ u = A.scalarNorm 2 δ u +
      ∑ q, eLpNorm (ordered ⊤ 2 (A.scalarPiece u q)) 4 volume := by
  rw [CoreAtlas.xNorm,CoreAtlas.fourth]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun q _ =>
    eLpNorm_congr_norm_ae (.of_forall fun x => hessian_eq_ordered _ _ x))

theorem common_atlas (A : AtlasData hg) (B : AtlasData hg')
    (he : A.toCoreAtlas = B.toCoreAtlas) (δ : ℝ) (u : M → ℝ) :
    (A.MemX δ u ↔ B.MemX δ u) ∧ A.xNorm δ u = B.xNorm δ u ∧
      A.yNorm δ u = B.scalarNorm 0 (δ-2) u + eLpNorm u 4 A.μ ∧
      B.yNorm δ u = A.scalarNorm 0 (δ-2) u + eLpNorm u 4 B.μ := by
  rw [AtlasData.yNorm,AtlasData.yNorm,he]
  exact ⟨Iff.rfl,rfl,rfl,rfl⟩

end Curvature.Graph.Spaces
