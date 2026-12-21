import Curvature.Atoms.WeakRegular.Quarter
import Curvature.Atoms.WeakRegular.Scalar
import Curvature.Atoms.FaceMeasure.Section
import Curvature.Heat.HermitianForm

/-!
# Scalar trace on the lower section

In `st:strategyoftheproof:weakly-regular` the trace is a class in the
range of the fourth root of the scalar resolvent on the actual lower
section. Its size is the norm of the unique preimage. This also handles
an empty cut without introducing a second trace convention.
-/

open Filter MeasureTheory Bundle
open scoped ENNReal Bundle ContDiff InnerProductSpace Manifold

noncomputable section

namespace Curvature.Atoms.Scalar

open Heat Hermitian

attribute [local instance] InnerProductSpace.complexToReal

local notation "E" => Bel.Boundary.Plane
local notation "I" => 𝓘(ℝ,E)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField 𝓘(ℝ,Bel.Boundary.Plane) M} (hg : IsRiemannian 𝓘(ℝ,Bel.Boundary.Plane) g)

local notation "C" => SmoothAction.coordinates (action M)
local notation "μ" => hg.toSmoothMetric.volumeMeasure e

/-- The constant line with its flat metric connection. -/
def scalarForm : ClosedForm ((C).Space μ)
    (volumeGraph hg (connection M) (smooth M) (action M) (complex M) C e).Domain :=
  closedForm hg (connection M) (smooth M) (compatible M) (action M) (complex M) C e

/-- A real trace function represents an element of the half space,
with the specified norm. -/
def Trace (f : M → ℝ) (r : ℝ) : Prop :=
  ∃ u : (scalarForm hg).Half, ‖u‖ = r ∧
    ∀ᵐ x ∂μ, (C).representative ((scalarForm hg).halfInclusion u) x = (f x : ℂ)

theorem trace_unique {f : M → ℝ} {r s : ℝ} (hr : Trace hg f r) (hs : Trace hg f s) :
    r = s := by
  obtain ⟨u,rfl,hu⟩ := hr
  obtain ⟨v,rfl,hv⟩ := hs
  apply congrArg norm
  apply (scalarForm hg).halfInclusion_injective
  apply ((C).classOf_representative _).symm.trans
  apply ((C).represents_iff _ _).mpr
  filter_upwards [hu,hv] with x hx hy using hx.trans hy.symm

theorem trace_iff {f : M → ℝ} {r : ℝ} (hf : Measurable f) :
    Trace hg f r ↔
      ∃ h : Hilbert.Sections.MemL2 ℂ μ (show ∀ x, Line M x from fun x => (f x : ℂ)),
        ∃ v : (C).Space μ, (scalarForm hg).quarter v = (C).classOf h ∧ ‖v‖ = r := by
  let s : ∀ x, Line M x := fun x => (f x : ℂ)
  constructor
  · rintro ⟨u,rfl,hu⟩
    let q := (scalarForm hg).halfInclusion u
    have hs : Hilbert.Sections.MemL2 ℂ μ s := by
      apply (mem_iff μ (fun x => (f x : ℂ))).mpr
      have hh := (mem_iff μ (show M → ℂ from (C).representative q)).mp
        ((C).mem_representative q)
      exact ⟨Complex.continuous_ofReal.measurable.comp hf,hh.2.ae_eq hu⟩
    exact ⟨hs,u.preimage,(((C).represents_iff q hs).mpr
      (hu.mono fun _ he => he.symm)).symm,rfl⟩
  · rintro ⟨hs,v,hv,rfl⟩
    refine ⟨⟨v⟩,rfl,?_⟩
    exact (((C).represents_iff _ hs).mp hv.symm).mono fun _ he => he.symm

theorem empty_spaces [IsEmpty M] :
    Subsingleton ((C).Space μ) ∧ Subsingleton (scalarForm hg).Half := by
  have hs : Subsingleton ((C).Space μ) := by
    refine ⟨fun u v => ?_⟩
    obtain ⟨_,hu,rfl⟩ := (C).exists_classOf u
    obtain ⟨_,hv,rfl⟩ := (C).exists_classOf v
    exact ((C).classOf_eq_iff hu hv).mpr (.of_forall fun x => isEmptyElim x)
  exact ⟨hs,⟨fun u v => (scalarForm hg).halfInclusion_injective (hs.elim _ _)⟩⟩

theorem trace_empty [IsEmpty M] (f : M → ℝ) (r : ℝ) : Trace hg f r ↔ r = 0 := by
  have hz : Trace hg f 0 := ⟨0,norm_zero,.of_forall fun x => isEmptyElim x⟩
  exact ⟨fun hr => trace_unique hg hr hz, fun hr => hr.symm ▸ hz⟩

end Curvature.Atoms.Scalar

namespace Curvature.Atoms.NullFace

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)
    [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]

local notation "P" => Section (t ∘ j) a

def initialTrace (f : M → ℝ) (r : ℝ) : Prop :=
  letI := (h.charts a).charted
  letI := (h.charts a).manifold
  letI : SecondCountableTopology P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  Scalar.Trace (h.section_metric a) (fun x => f x.val) r

theorem initialTrace_unique {f : M → ℝ} {r s : ℝ}
    (hr : h.initialTrace f r) (hs : h.initialTrace f s) : r = s := by
  letI := (h.charts a).charted
  letI := (h.charts a).manifold
  letI : SecondCountableTopology P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact Scalar.trace_unique (h.section_metric a) hr hs

theorem initialTrace_empty [IsEmpty (Section (t ∘ j) a)] (f : M → ℝ) (r : ℝ) :
    h.initialTrace f r ↔ r = 0 := by
  letI := (h.charts a).charted
  letI := (h.charts a).manifold
  letI : SecondCountableTopology P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact Scalar.trace_empty (h.section_metric a) _ r

end Curvature.Atoms.NullFace
