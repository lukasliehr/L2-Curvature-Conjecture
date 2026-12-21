import Curvature.Weighted.Elliptic.Completion.Realization
import Curvature.Green.Capacity.Sobolev

/-!
# An atlas-wide Sobolev constant for the energy completion

Lemma 16.8. The reference constant is selected before the metric
and its comparison factor. The energy class characterization holds
for this bound and also for every other test Sobolev bound.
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

namespace CoreAtlas
variable (A : CoreAtlas M)

theorem common_bound : ∃ S : ℝ, 0 < S ∧ ∀ {g : BilinearField I M}
    (hg : IsRiemannian I g) (D : AtlasData hg), D.toCoreAtlas = A →
      SobolevBound hg (D.Λ^(3/2:ℝ) * S) :=
  A.common (fun _ D _ => D.aeEnds.sobolev)

def Sstar := Classical.choose A.common_bound

theorem Sstar_pos : 0 < A.Sstar := (Classical.choose_spec A.common_bound).1

end CoreAtlas

namespace AtlasData
variable (A : AtlasData hg)

def Sg := A.Λ^(3/2:ℝ) * A.Sstar

theorem Sg_pos : 0 < A.Sg :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le A.one) _) A.Sstar_pos

theorem sobolev : SobolevBound hg A.Sg :=
  (Classical.choose_spec A.common_bound).2 hg A rfl

abbrev Energy := Space A.sobolev

theorem completion :
    (∀ u : M → ℝ, (∃ b : A.Energy, ⇑b.value =ᵐ[A.μ] u) ↔
      MemLp u 6 A.μ ∧ ∃ q, Green.WeakDifferential hg univ u q ∧
        MemLp (covectorLength g q) 2 A.μ) ∧
    DenseRange (Green.Energy.test A.sobolev) ∧
    ∀ b : A.Energy, ‖b‖ = (eLpNorm (covectorLength g (Hilbert.ManifoldEnergy.covector b))
      2 A.μ).toReal ∧ ‖b.value‖ ≤ A.Sg * ‖b‖ :=
  ⟨A.energy_iff A.sobolev,Green.Energy.test_dense _,fun b => ⟨Green.Energy.norm_eq b,b.sobolev⟩⟩

end AtlasData
end Curvature.Weighted.Elliptic
