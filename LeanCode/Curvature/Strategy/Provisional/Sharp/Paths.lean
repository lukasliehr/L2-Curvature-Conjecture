import Curvature.Optical.Bootstrap.GraphSource.Paths
import Curvature.Strategy.Provisional.Ordinary.GraphPaths
import Curvature.Strategy.Provisional.Sharp.Fields

/-!
# The curvature paths of a graph face

For Lemma `st:fd152-2:sharp`. The paths of `st:fd152-2:graph-paths` in the oriented bases of the
labels are the Cartesian component lists of the graph branch, up to the order of the indices. This
is the qualitative path condition of the first field of `st:fd112-2:prefix`.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.Bootstrap (ClassicalPath cartesian)
open Optical.NormalData (Event Sign)
open Sharp.Frame (ListSpace SlabField words)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}

local notation "𝓧" => ClosedData.cylinder 0 S R₂

/-- The entries of a covariant list in the order of the frame component lists. -/
def slotOrder (k : ℕ) : EuclideanSpace ℝ (Fin k → Fin 2) →L[ℝ] ListSpace (0+k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun w => u ((words 0 k).symm w).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

namespace FaceChart

variable {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ) {c : ℝ}

theorem path_tensor {k : ℕ} {F : SlotField k} {G : SlabField 0 k}
    (hF : ClassicalPath (s := S) (C.components c F)) (hG : EqOn G (C.planeField c F) 𝓧) :
    ClassicalPath (s := S) (cartesian G) :=
  (hF.map (slotOrder k)).congr fun z hz => by
    refine PiLp.ext fun w => ?_
    rw [cartesian,hG hz]
    exact (C.planeField_components c F z _ _).symm

theorem path_scalar {F : SlotField 0} {f : ℝ × R₂ → ℝ}
    (hF : ClassicalPath (s := S) (C.components c F))
    (hf : ∀ z ∈ 𝓧, f z = F (C.face c z) Fin.elim0) : ClassicalPath (s := S) f :=
  (hF.map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.elim0 : Fin 0 → Fin 2))).congr fun z hz => by
    refine Eq.trans ?_ (hf z hz).symm
    exact congrArg (F (C.face c z)) (Subsingleton.elim _ _)

end FaceChart

/-- The path condition of the prefix on every level of the graph branch. -/
theorem PrefixLabels.branch_paths (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign)
    (θ : Sphere) (c : ℝ) (hp : L.Paths) : (L.branch H σ θ).ContinuousLists c where
  alpha := (L.graphChart σ θ).path_tensor (hp σ θ c).alpha fun _ hz => L.alpha_eq H σ θ c hz
  beta := (L.graphChart σ θ).path_tensor (hp σ θ c).beta fun _ hz => L.beta_eq H σ θ c hz
  rho := (L.graphChart σ θ).path_scalar (hp σ θ c).rho fun _ hz => L.rho_eq H σ θ c hz
  sigma := (L.graphChart σ θ).path_scalar (hp σ θ c).sigma fun _ hz => L.sigma_eq H σ θ c hz
  betaBar := (L.graphChart σ θ).path_tensor (hp σ θ c).betaBar
    fun _ hz => L.betaBar_eq H σ θ c hz

end Curvature.Strategy.Provisional
