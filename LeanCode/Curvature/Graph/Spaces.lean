import Curvature.Graph.Spaces.Arrays
import Curvature.Graph.Spaces.Partition
import Curvature.Weighted.Elliptic.XSpace
import Curvature.Weighted.Elliptic.SourceSpace.Weighted

/-!
# Partition spaces for the graph equation

Definition 28.16 (`st:fd030-3:spaces`). Use the actual Jacobi
spaces and their sum norms. Equality of either class is equivalent
to agreement almost everywhere in the labels of every member of
a finite smooth covering family. A single core atlas fixes the
domain space without choosing a metric.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Spaces
set_option synthInstance.maxHeartbeats 80000
open Weighted (X ordered)
open Weighted.Elliptic (CoreAtlas AtlasData)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g g' : BilinearField I M} {hg : IsRiemannian I g} {hg' : IsRiemannian I g'}

abbrev Xδ (A : CoreAtlas M) (δ : ℝ) := A.XSpace δ

theorem domain_norm (A : CoreAtlas M) {δ : ℝ} (u : Xδ A δ) :
    ‖u‖ₑ = A.scalarNorm 2 δ (A.reprX u) +
      ∑ q, eLpNorm (ordered ⊤ 2 (A.scalarPiece (A.reprX u) q)) 4 volume :=
  (A.xNorm_eq u).trans (xNorm_ordered A _ _)

theorem common_domain (A : AtlasData hg) (B : AtlasData hg')
    (he : A.toCoreAtlas = B.toCoreAtlas) (δ : ℝ) :
    Xδ A.toCoreAtlas δ = Xδ B.toCoreAtlas δ :=
  congrArg (fun C => Xδ C δ) he

variable [MeasurableSpace M] [BorelSpace M]

abbrev Yδ (A : AtlasData hg) (δ : ℝ) := A.Y δ

theorem source_norm (A : AtlasData hg) {δ : ℝ} (u : Yδ A δ) :
    ‖u‖ₑ = A.scalarNorm 0 (δ-2) (A.yRepr δ u) + eLpNorm (A.yRepr δ u) 4 A.μ :=
  A.y_norm δ u

variable {ι : Type*} [Countable ι] (c : ι → OpenPartialHomeomorph M X)
    (hc : ∀ i, c i ∈ maximalAtlas I ∞ M) (hu : ⋃ i, (c i).source = univ)
include hc hu

theorem domain_eq (hg : IsRiemannian I g) (A : CoreAtlas M) {δ : ℝ} (u v : Xδ A δ) :
    u = v ↔ ∀ i, (A.reprX u ∘ (c i).symm) =ᵐ[volume.restrict (c i).target]
      (A.reprX v ∘ (c i).symm) := by
  refine ⟨by rintro rfl _; exact EventuallyEq.rfl,fun h => ?_⟩
  exact A.xSpace_ext ((ae_cover hg c hc hu (fun x => A.reprX u x = A.reprX v x)).mpr h)

theorem source_eq (A : AtlasData hg) {δ : ℝ} (u v : Yδ A δ) :
    u = v ↔ ∀ i, (A.yRepr δ u ∘ (c i).symm) =ᵐ[volume.restrict (c i).target]
      (A.yRepr δ v ∘ (c i).symm) := by
  refine ⟨by rintro rfl _; exact EventuallyEq.rfl,fun h => ?_⟩
  exact A.y_ext δ ((ae_cover hg c hc hu (fun x => A.yRepr δ u x = A.yRepr δ v x)).mpr h)

end Curvature.Graph.Spaces
