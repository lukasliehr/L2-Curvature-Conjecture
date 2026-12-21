import Curvature.Weighted.Elliptic.Energy.Basic
import Curvature.Weighted.Elliptic.Completion

/-!
# Scalar energy space and weak operators

Definition 16.20. The Sobolev and Hardy constants for the actual
energy space use the same fixed atlas as the source weight. The
test pairing is stated separately for arbitrary smooth charts in
`Weighted.Elliptic.Operator`.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Weighted.Elliptic
open Green (covectorLength)
open Hilbert.ManifoldEnergy (SobolevBound Space tests)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

def CoreAtlas.sobolevConstant (A : CoreAtlas M) (Λ : ℝ) :=
  Λ^(3/2:ℝ) * A.Sstar

def CoreAtlas.energyConstant (A : CoreAtlas M) (Λ : ℝ) :=
  1 + 2*A.ne*Λ^2 + (A.nc * Λ^(3/2:ℝ) * volume.real (Metric.ball (0:X) 1))^(1/3:ℝ) *
    A.sobolevConstant Λ

namespace AtlasData
variable (A : AtlasData hg)

def Hg := A.hardyConstant A.Sg

theorem Hg_one : 1 ≤ A.Hg := A.hardyConstant_one A.Sg_pos.le

theorem energy_constants : A.Sg = A.sobolevConstant A.Λ ∧ A.Hg = A.energyConstant A.Λ :=
  ⟨rfl,rfl⟩

theorem energy_bounds (b : A.Energy) :
    ‖b.value‖ ≤ A.Sg * ‖b‖ ∧ MemLp (A.divWeight b.value) 2 A.μ ∧
      (eLpNorm (A.divWeight b.value) 2 A.μ).toReal ≤ A.Hg * ‖b‖ :=
  ⟨b.sobolev,A.hardy b⟩

end AtlasData
end Curvature.Weighted.Elliptic
