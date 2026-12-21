import Curvature.Measure.Coarea.NullMeasures.Product
import Curvature.Measure.Coarea.NullTransport

/-!
# The two null measures and spacetime disintegration

Proposition 30.23 (sc:coarea:null-measures). The area kernels include every
individual section, even at a cap. Each disintegration below supplies both
measurability and the nonnegative integral identity. For complex integrands
use SheetDisintegration.complex. The additional chart conclusions are
NullSetting.nuT_local, NullSetting.nuL_local and the two corresponding
TransportedChart integral identities.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting


namespace NullSetting
variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {f : M → ℝ≥0∞}
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ V)


theorem null_measures :
    (∀ F : M → ℝ≥0∞, Measurable F →
      Measurable (fun z : ℝ × ℝ => ∫⁻ p, F p ∂h.sectionMeasure z.1 z.2)) ∧
    h.toTemporalSlab.joint b = h.jointArea.withDensity (fun p => ENNReal.ofReal (h.b p)) ∧
    h.toTemporalSlab.dV a = h.jointArea.withDensity (fun p => ENNReal.ofReal (h.n p * h.b p)) ∧
    (∀ s r : ℝ, h.nuT s {q | t q.val = r} = 0 ∧ h.nuL s {q | t q.val = r} = 0) ∧
    (∀ s : ℝ, ∀ K : Set (Sheet u s), IsCompact K → h.nuT s K < ⊤ ∧ h.nuL s K < ⊤) ∧
    (∀ ho : h.Optical, ∀ s, h.nuL s = h.boundaryMeasure ho s) ∧
    SheetDisintegration (h.toTemporalSlab.joint b) h.nuT h.b ∧
    SheetDisintegration (h.toTemporalSlab.dV a) h.nuL h.b ∧
    SheetDisintegration (h.toTemporalSlab.dV a) h.nuT (fun p => h.n p * h.b p) :=
  ⟨fun _ => h.measurable_lintegral_section, h.joint_withDensity b, h.dV_withDensity a,
    fun s r => ⟨h.nuT_section s r,h.nuL_section s r⟩, fun s K => h.compact_finite s K,
    fun ho s => h.nuL_boundary s ho, h.joint_disintegration b, h.volume_disintegration a,
    h.volume_disintegration_time a⟩

end NullSetting
end Curvature.Coarea
