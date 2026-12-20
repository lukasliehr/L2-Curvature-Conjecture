import Curvature.DivCurl.Assembly.Ambient
import Curvature.DivCurl.Assembly.Ricci
import Curvature.DivCurl.Vacuum.Regular
import Curvature.DivCurl.CutoffLimit

/-!
# Completed-volume classes of the actual spatial fields

Corollary 135.9, `lem:divcurl:spacetime`. The pointwise lengths of the
second form and its derivative are continuous independently of any global
integrability. Only the former needs a finite global L² norm as input.
-/

open Filter Module MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)

theorem continuous_kLength : Continuous h.kLength :=
  h.continuous_kLength_of_regular (h.k_smooth _)

theorem continuous_dkLength : Continuous h.dkLength :=
  h.continuous_dkLength_of_regular (h.k_smooth _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E)

theorem measurable_kLength : Measurable (α := h.spatial.spatialSpace b) h.kLength :=
  h.spatial.spatialVolume_measurable b h.continuous_kLength.measurable

theorem measurable_dkLength : Measurable (α := h.spatial.spatialSpace b) h.dkLength :=
  h.spatial.spatialVolume_measurable b h.continuous_dkLength.measurable

theorem measurable_ambientLength : Measurable (α := h.spatial.spatialSpace b) h.ambientLength :=
  h.spatial.spatialVolume_measurable b h.continuous_ambientLength.measurable

theorem measurable_ricciLength : Measurable (α := h.spatial.spatialSpace b) h.ricciLength :=
  h.spatial.spatialVolume_measurable b h.continuous_ricciLength.measurable

/-- The tensor membership of Definition 135.1, with the completed
measurable space specified explicitly. -/
def kMemL2 : Prop :=
  @TensorMemLp E M _ _ _ _ _ _ _ h.spatial
    (inferInstance : MeasurableSpace (h.spatial.spatialSpace b)) 0 2
    (h.spatial.spatialVolume b) 2 h.kTensor

theorem kMemL2_iff_finite :
    h.kMemL2 b ↔ h.spatial.tensorLp b 2 univ h.kTensor < ⊤ :=
  ⟨fun hK => hK.2, fun hf => ⟨h.measurable_kLength b, hf⟩⟩

theorem kMemL2_iff_scalar :
    h.kMemL2 b ↔ MemLp (α := h.spatial.spatialSpace b) h.kLength 2
      (h.spatial.spatialVolume b) := by
  rw [h.kMemL2_iff_finite b, IsRiemannian.tensorLp, IsRiemannian.scalarLp_univ]
  exact ⟨fun hf => ⟨(h.measurable_kLength b).aestronglyMeasurable, hf⟩, fun hK => hK.2⟩

/-- A representative of the L² class of the length, with its exact norm. -/
theorem kLength_class (hK : h.kMemL2 b) :
    ∃ f : Lp ℝ 2 (h.spatial.spatialVolume b),
      f =ᵐ[h.spatial.spatialVolume b] h.kLength ∧
      ‖f‖ = (h.spatial.tensorLp b 2 univ h.kTensor).toReal := by
  have hm := (h.kMemL2_iff_scalar b).mp hK
  rw [IsRiemannian.tensorLp, IsRiemannian.scalarLp_univ]
  exact ⟨hm.toLp h.kLength, hm.coeFn_toLp, Lp.norm_toLp _ hm⟩

end Curvature.DivCurl.MaximalVacuum
