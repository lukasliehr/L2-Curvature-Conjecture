import Curvature.Weighted.Elliptic.Critical.Weak.Testing

/-!
# An energy solution satisfies the chart equations

Step 2 of `sc:weighted-elliptic:scalar-critical`. Extend each
compact chart test smoothly by zero and apply the weak energy
identity. The local Hessian estimate needs only local control of
the source, together with the smoothness of the potential.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData

open Hilbert.ManifoldEnergy (tests covector)
open Harmonic (metricMatrix volumeMeasure)
open Green (Covector entries pair)
open Green.Energy (test test_value test_covector)
local notation "I" => 𝓘(ℝ,X)
local notation "e₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {c : OpenPartialHomeomorph M X} {V f : M → ℝ}


variable [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {A : AtlasData hg} {b : A.Energy}

namespace EnergySolution

variable (h : A.EnergySolution V f b)
include h

theorem chart (hc : c ∈ maximalAtlas I ∞ M) :
    Geometric.WeakSolution (target c) (metricMatrix c g) (V ∘ c.symm) (f ∘ c.symm)
      (b.value ∘ c.symm) := by
  refine ⟨Operator.chart_metric hg hc,
    (A.source_local h.potential).2.chart hc (subset_univ _),
    (A.source_local h.source).1.chart hc (subset_univ _),
    A.energy_local b hc,fun φ => ?_⟩
  obtain ⟨t,hs,he⟩ := Completion.lift_test hc φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  have hh := A.energy_test_integral b hc t hs φ he (h.interaction _) (h.forcing _)
  exact hh.symm.trans (sub_eq_zero.mpr (h.equation _))

theorem local_two (hV : A.Potential V) : LocalScalar 2 b.value := by
  intro c hc
  exact (h.chart hc).local_two (contMDiffOn_iff_contDiffOn.mp
    (hV.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc)))

theorem operator_eq (hV : A.Potential V) :
    f =ᵐ[A.μ] operator hg V b.value :=
  (operator_weak_iff hg (A.source_local h.potential).1 (h.local_two hV)).mp fun _ hc => h.chart hc

end EnergySolution
end Curvature.Weighted.Elliptic.AtlasData
