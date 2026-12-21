import Curvature.Hilbert.ManifoldEnergy.Tests
import Curvature.Hilbert.Sections.Tangent

/-!
# The scalar energy tests on a Riemannian three-manifold

For `st:hilbert-a:identification`, use the Borel volume and the actual
compact supports. The frame need only be measurable. The norm of the
differential is continuous independently of the choice of frame.
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)
local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (U : Ortho hg)
local notation "T" => (fun x : M => TangentSpace I x)

/-- A covector encoded in the chosen coordinates has the dual norm. -/
theorem dual_norm (x : M) (z : X) :
    letI : RiemannianBundle T := hg.tangentMetric
    ‖evaluate hg U x z‖ = ‖z‖ := by
  letI : RiemannianBundle T := hg.tangentMetric
  change ‖g x ((U.iso x).symm z)‖ = _
  rw [← Sections.cotangentIso_symm hg U x z,LinearIsometryEquiv.norm_map]

theorem d_norm (t : M → ℝ) (x : M) :
    ‖d hg U t x‖ = Real.sqrt (g x (gradient I g t x) (gradient I g t x)) := by
  letI : RiemannianBundle T := hg.tangentMetric
  exact ((U.iso x).norm_map _).trans (hg.tangent_norm _ _)

theorem d_pair (s t : M → ℝ) (x : M) :
    ⟪d hg U s x,d hg U t x⟫ = g x (gradient I g s x) (gradient I g t x) := by
  letI : RiemannianBundle T := hg.tangentMetric
  refine ((U.iso x).inner_map_map _ _).trans ?_
  exact congrArg (fun h : BilinearField I M => h x (gradient I g s x) (gradient I g t x))
    hg.bundleMetric_inner

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

theorem chain_tests : ChainTests (volumeMeasure hg) (tests M) (differential hg U) := by
  letI : RiemannianBundle T := hg.tangentMetric
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties _).1
  constructor
  · intro t
    exact (smooth t).continuous.memLp_of_hasCompactSupport (compact t)
  · intro t
    have hc : Continuous (fun x => ‖d hg U t.val x‖) := by
      simpa only [d,LinearIsometryEquiv.norm_map] using
        Sections.gradient_norm_continuous hg (smooth t)
    have hk : HasCompactSupport (fun x => ‖d hg U t.val x‖) :=
      HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport t.val) from compact t)
        (Function.support_subset_iff'.mpr fun _ hx => by rw [d_zero hg U hx,norm_zero])
    have hm : Measurable (d hg U t.val) :=
      U.measurable_toCoords (Sections.gradient_measurable hg (smooth t))
    exact (hc.memLp_of_hasCompactSupport hk).mono hm.aestronglyMeasurable
      (.of_forall fun _ => (norm_norm _).symm.le)
  · intro t ψ hψ h₀
    exact ⟨⟨ψ ∘ t.val,hψ.contMDiff.comp (smooth t),(compact t).comp_left h₀⟩,
      rfl,.of_forall (d_comp hg U t hψ)⟩

end Curvature.Hilbert.ManifoldEnergy
