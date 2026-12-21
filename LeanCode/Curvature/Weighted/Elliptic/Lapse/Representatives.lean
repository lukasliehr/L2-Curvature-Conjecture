import Curvature.Weighted.Elliptic.Lapse.Regularity
import Curvature.Weighted.Elliptic.Lapse.Bounds

/-!
# Uniqueness and normalization of the real representatives

For `sc:weighted-elliptic:normalized-lapse` work in the central
domain for the complementary lapse and the Poisson solution. The
constant one itself need not lie in that space. At zero potential
both central representatives vanish identically.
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


theorem complement_eq : (fun p => 1 - A.lapse hV p) = A.correction hV := by
  funext p
  rw [lapse,sub_sub_cancel]

theorem complement_mem : A.MemScalar 2 (-1/2) (fun p => 1 - A.lapse hV p) :=
  (A.exists_repr hg le_rfl).mpr ⟨_,(A.lapse_ae hV).symm⟩

theorem psi_mem : A.MemScalar 2 (-1/2) (A.psi hV) :=
  (A.exists_repr hg le_rfl).mpr ⟨_,(A.psi_ae hV).symm⟩

theorem complement_unique : ∃! u : M → ℝ, ContMDiff I L ∞ u ∧
    u =ᵐ[A.μ] A.repr (A.inverse hV (A.sourceClass hV.weighted)) := by
  refine ⟨A.correction hV,⟨A.correction_smooth hV,A.centralValue_ae _⟩,fun v hv => ?_⟩
  exact A.centralValue_unique _ hv.1.continuous hv.2

theorem psi_unique : ∃! u : M → ℝ, ContMDiff I L ∞ u ∧
    u =ᵐ[A.μ] A.repr (A.inverse A.zero_potential (A.sourceClass hV.weighted)) := by
  refine ⟨A.psi hV,⟨A.psi_smooth hV,A.psi_ae hV⟩,fun v hv => ?_⟩
  exact A.centralValue_unique _ hv.1.continuous hv.2

theorem sourceClass_zero : A.sourceClass A.zero_potential.weighted = 0 :=
  A.space_ext ((A.sourceClass_repr A.zero_potential.weighted).trans
    (A.repr_zero hg 0 (-5/2)).symm)

theorem centralValue_zero : A.centralValue 0 = 0 :=
  CoreAtlas.continuous_unique (A.centralValue_continuous _) continuous_const
    ((A.centralValue_ae 0).trans (A.repr_zero hg 2 (-1/2)))

theorem psi_zero : A.psi A.zero_potential = 0 := by
  rw [psi,A.sourceClass_zero,map_zero,A.centralValue_zero]

theorem lapse_zero : A.lapse A.zero_potential = 1 := by
  funext p
  rw [lapse,correction,A.sourceClass_zero,map_zero,A.centralValue_zero,Pi.zero_apply,
    sub_zero,Pi.one_apply]

theorem psi_norm :
    (A.scalarNorm 2 (-1/2) (A.psi hV)).toReal =
      ‖A.inverse A.zero_potential (A.sourceClass hV.weighted)‖ := by
  rw [← A.norm_eq_of_ae hg _ (A.psi_ae hV).symm,toReal_enorm]
  rfl

end AtlasData
end Curvature.Weighted.Elliptic
