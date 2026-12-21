import Curvature.Weighted.Elliptic.Critical.Weak.Local
import Curvature.Weighted.Elliptic.Solution.Form

/-!
# Equivalence between the scalar energy equation and the local operator

Steps 2 and 5 of `sc:weighted-elliptic:scalar-critical`. To pass
back from the local equation, test in each partition chart and sum
the two continuous linear functionals on the actual energy space.
Their equality on all compact tests extends by density.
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
    (A : AtlasData hg)

omit [MeasurableSpace M] [BorelSpace M] in
def testPiece (t : tests M) (i : A.Index) : tests M :=
  ⟨A.ζ i * t.val,(A.smooth i).mul t.property.1,t.property.2.mul_left⟩

omit [MeasurableSpace M] [BorelSpace M] in
theorem testPiece_support (t : tests M) (i : A.Index) :
    tsupport (A.testPiece t i).val ⊆ (A.chart i).source :=
  tsupport_mul_subset_left.trans (A.support_source i)

omit [MeasurableSpace M] [BorelSpace M] in
theorem sum_testPiece (t : tests M) : ∑ i, A.testPiece t i = t := by
  apply Subtype.ext
  funext p
  rw [Submodule.coe_sum,Finset.sum_apply]
  change ∑ i, A.ζ i p * t.val p = t.val p
  rw [← Finset.sum_mul,A.partition,one_mul]

theorem supported_equation (hV : A.Potential V) (hf : A.EnergySource f) (b : A.Energy)
    (hc : c ∈ maximalAtlas I ∞ M)
    (h : Geometric.WeakSolution (target c) (metricMatrix c g) (V ∘ c.symm) (f ∘ c.symm)
      (b.value ∘ c.symm))
    (t : tests M) (hs : tsupport t.val ⊆ c.source) :
    A.form hV.weighted b (test A.sobolev t) = A.rhs hf (test A.sobolev t) := by
  obtain ⟨φ,he⟩ := transfer_test hc t hs
  rw [A.form_apply,A.rhs_apply]
  exact sub_eq_zero.mp ((A.energy_test_integral b hc t hs φ he
    (A.interaction_integrable hV b _) (A.forcing_integrable hf _)).trans (h.equation φ))

theorem energy_of_operator (hV : A.Potential V) (hf : A.EnergySource f) (b : A.Energy)
    (hb : LocalScalar 2 b.value) (he : f =ᵐ[A.μ] operator hg V b.value) :
    A.EnergySolution V f b := by
  have hw := (operator_weak_iff hg (A.source_local hV.weighted).1 hb).mpr he
  apply A.energy_intro hV hf b
  intro t z
  have hsum : z = ∑ i, test A.sobolev (A.testPiece t i) := by
    rw [← map_sum,A.sum_testPiece]
  rw [← A.form_apply hV.weighted,← A.rhs_apply hf,hsum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    A.supported_equation hV hf b (A.atlas i) (hw _ (A.atlas i)) _ (A.testPiece_support t i)

theorem energy_iff_operator (hV : A.Potential V) (hf : A.EnergySource f) (b : A.Energy) :
    A.EnergySolution V f b ↔ LocalScalar 2 b.value ∧ f =ᵐ[A.μ] operator hg V b.value :=
  ⟨fun h => ⟨h.local_two hV,h.operator_eq hV⟩,fun h => A.energy_of_operator hV hf b h.1 h.2⟩

end Curvature.Weighted.Elliptic.AtlasData
