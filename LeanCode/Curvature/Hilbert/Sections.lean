import Curvature.Hilbert.Sections.Frame
import Curvature.Hilbert.SectionL2

/-!
# Square-integrable sections in a finite-rank Riemannian bundle

Definition 6.9 (`st:fd006-1:bundle-data`) and Lemma 6.10
(`st:fd006-1:measurable-frame`). The Borel choice of orthonormal
coordinates can be made once for all measures. For any given measure,
the induced linear isometric equivalence acts on the original a.e.
classes and identifies the inner product with the integral pairing.
-/

open Filter MeasureTheory Bundle Module
open scoped Bundle ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert.Sections

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [SecondCountableTopology M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    [IsContMDiffRiemannianBundle I ∞ F V]

include I

omit [OpensMeasurableSpace M] in
theorem MeasurableSection.norm {s : ∀ x, V x} (hs : MeasurableSection F s) :
    Measurable (fun x => ‖s x‖) := by
  obtain ⟨U⟩ := measurable_frame (V := V) I (finBasis ℝ F)
  exact U.measurable_norm hs

theorem measurable_frame_l2 {m : ℕ} (hm : finrank ℝ F = m) :
    ∃ U : Frame F V m, ∀ μ : Measure M,
      ∃ U₂ : L2 U μ ≃ₗᵢ[ℝ] Lp (Model m) 2 μ,
        (∀ (s : ∀ x, V x) (hs : MemL2 F μ s), ⇑(U₂ (U.classOf hs)) =ᵐ[μ] U.toCoords s) ∧
        ∀ (s t : ∀ x, V x) (hs : MemL2 F μ s) (ht : MemL2 F μ t),
          Integrable (fun x => ⟪s x,t x⟫) μ ∧
          ⟪U.classOf hs,U.classOf ht⟫ = ∫ x, ⟪s x,t x⟫ ∂μ := by
  obtain ⟨U⟩ := measurable_frame (V := V) I (finBasisOfFinrankEq ℝ F hm)
  refine ⟨U,fun μ => ⟨U.sectionIso μ,fun _ hs => U.sectionIso_ae hs,fun _ _ hs ht => ?_⟩⟩
  exact ⟨(U.classOf_pairing hs ht).1,(U.classOf_pairing hs ht).2.1⟩

end Curvature.Hilbert.Sections
