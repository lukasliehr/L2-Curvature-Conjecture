import Curvature.Weighted.Elliptic.Critical

/-!
# Real central inverses and their continuous representatives

For `sc:weighted-elliptic:normalized-lapse` the source is the same
class in both inversions. The operator in the second inversion has
identically zero potential. The functions below are the unique
continuous representatives supplied by the central embedding.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

open Harmonic (laplacian volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "L" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}


namespace AtlasData

variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) {V f : M → ℝ} (hV : A.Potential V)

set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 520000


def sourceClass (hf : A.EnergySource f) : A.Space 0 (-5/2) :=
  ((A.exists_repr hg (by decide : 0 ≤ 2)).mp ((A.source_iff f).mpr hf)).choose

theorem sourceClass_repr (hf : A.EnergySource f) :
    A.repr (A.sourceClass hf) =ᵐ[A.μ] f :=
  ((A.exists_repr hg (by decide : 0 ≤ 2)).mp ((A.source_iff f).mpr hf)).choose_spec

theorem sourceClass_size (hf : A.EnergySource f) :
    A.sourceSize (A.repr (A.sourceClass hf)) = A.sourceSize f := by
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_ae ((A.sourceClass_repr hf).mono fun p hp => congrArg (A.w p * ·) hp)

def centralValue (x : A.Space 2 (-1/2)) : M → ℝ :=
  (A.central_embedding (A.mem_repr le_rfl x)).exists.choose

theorem centralValue_continuous (x : A.Space 2 (-1/2)) : Continuous (A.centralValue x) :=
  (A.central_embedding (A.mem_repr le_rfl x)).exists.choose_spec.1

theorem centralValue_ae (x : A.Space 2 (-1/2)) : A.centralValue x =ᵐ[A.μ] A.repr x :=
  (A.central_embedding (A.mem_repr le_rfl x)).exists.choose_spec.2.1

theorem centralValue_unique (x : A.Space 2 (-1/2)) {u : M → ℝ}
    (hu : Continuous u) (he : u =ᵐ[A.μ] A.repr x) : u = A.centralValue x :=
  CoreAtlas.continuous_unique hu (A.centralValue_continuous x) (he.trans (A.centralValue_ae x).symm)

def correction := A.centralValue (A.inverse hV (A.sourceClass hV.weighted))
def lapse (p : M) := 1 - A.correction hV p
def psi := A.centralValue (A.inverse A.zero_potential (A.sourceClass hV.weighted))

theorem lapse_ae :
    (fun p => 1 - A.lapse hV p) =ᵐ[A.μ] A.repr (A.inverse hV (A.sourceClass hV.weighted)) := by
  simpa only [lapse,sub_sub_cancel,correction] using
    A.centralValue_ae (A.inverse hV (A.sourceClass hV.weighted))

theorem psi_ae :
    A.psi hV =ᵐ[A.μ] A.repr (A.inverse A.zero_potential (A.sourceClass hV.weighted)) :=
  A.centralValue_ae _

end AtlasData
end Curvature.Weighted.Elliptic
