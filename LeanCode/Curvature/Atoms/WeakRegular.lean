import Curvature.Atoms.WeakRegular.Initial
import Curvature.Atoms.WeakRegular.Norm
import Curvature.Atoms.WeakRegular.Regularity
import Curvature.Measure.Coarea.NullSetting.Smooth

/-!
# Weakly regular null hypersurfaces

Definition 36.3 (`st:strategyoftheproof:weakly-regular`). The observer
norm measures the ambient outputs of the two connection derivatives.
The generator input is the normalized null vector itself. The scalar
trace is taken on the whole initial section, even when it is empty.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace Curvature.Atoms.NullFace

open Bel.Boundary Observer

local notation "A" => 𝓡∂ 3
local notation "S" => 𝓘(ℝ,Plane)
local notation "R" => 𝓘(ℝ,ℝ)

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)
    [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N]

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

omit [SecondCountableTopology M] in
/-- The nonnegative integrands in the first test are Borel on the
whole face, including its boundary. -/
theorem derivative_measurable :
    Measurable (fun p => ‖h.derivativeLength h.L p‖ₑ ^ (3 : ℝ)) ∧
    Measurable (fun p => ‖h.derivativeLength h.Nfield p‖ₑ ^ (3 : ℝ)) :=
  ⟨h.continuous_derivatives.1.measurable.enorm.pow_const _,
    h.continuous_derivatives.2.measurable.enorm.pow_const _⟩

omit [SecondCountableTopology M] in
/-- Scalar tests use open extensions across the caps as in (C1).
In particular both derivative lengths in H2 are measurable. -/
theorem test_measurable {f : M → ℝ} (hf : SmoothScalar A f) :
    Measurable (h.sectionGradient f) ∧ Measurable (h.Lf f) :=
  ⟨(h.continuous_sectionGradient (Coarea.scalar_contMDiff hf)).measurable,
    (h.smooth_Lf (Coarea.scalar_contMDiff hf)).continuous.measurable⟩

variable [T2Space M]

/-- H1 and H2 share a single bound. The hypotheses on `f` are exactly
smoothness, the three square-integrability tests and a finite trace.
Every size is measured before any finiteness of the sixth norm is known. -/
structure WeakRegular (C : ℝ) : Prop where
  one_le : 1 ≤ C
  H1 : eLpNorm (h.derivativeLength h.L) 3 h.faceMeasure +
    eLpNorm (h.derivativeLength h.Nfield) 3 h.faceMeasure ≤ ENNReal.ofReal C
  H2 : ∀ f : M → ℝ, SmoothScalar A f →
    MemLp (h.sectionGradient f) 2 h.faceMeasure →
    MemLp (h.Lf f) 2 h.faceMeasure → MemLp f 2 h.faceMeasure →
    ∀ r : ℝ, h.initialTrace f r →
      eLpNorm f 6 h.faceMeasure ≤ ENNReal.ofReal C *
        (eLpNorm (h.sectionGradient f) 2 h.faceMeasure +
          eLpNorm (h.Lf f) 2 h.faceMeasure + eLpNorm f 2 h.faceMeasure + ENNReal.ofReal r)

/-- For each choice of face carrier, the embeddings satisfying the
two tests. The larger slab may contain both of the specified caps. -/
def family (J : ModelWithCorners ℝ F K) [IsManifold J ∞ N]
    (g : BilinearField J N) (t : N → ℝ) (a b C : ℝ) : Set (M → N) :=
  {j | ∃ h : NullFace J g t a b j, h.WeakRegular C}

theorem mem_family {C : ℝ} : j ∈ family J g t a b C ↔ h.WeakRegular C :=
  ⟨fun ⟨_,hr⟩ => hr,fun hr => ⟨h,hr⟩⟩

/-- The empty family has zero supremum for every extended size. -/
theorem empty_sup {C : ℝ} (he : family J g t a b C = (∅ : Set (M → N)))
    (size : (M → N) → ℝ≥0∞) : (⨆ k ∈ family J g t a b C, size k) = 0 := by
  simp [he]

end Curvature.Atoms.NullFace
