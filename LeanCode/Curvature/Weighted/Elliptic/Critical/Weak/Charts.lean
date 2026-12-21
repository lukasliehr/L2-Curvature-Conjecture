import Curvature.Weighted.Elliptic.Energy
import Curvature.Weighted.Elliptic.Recovery.Weak

/-!
# Scalar energy gradients and coordinate test functions

Steps 2 and 5 of `sc:weighted-elliptic:scalar-critical`. The real
energy value has one weak derivative locally on every chart. Its
coordinate representative and an arbitrary compact test pair by
contracting with the actual inverse metric in that chart.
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


theorem chart_pair (hg : IsRiemannian I g) (hc : c ∈ maximalAtlas I ∞ M)
    {y : X} (hy : y ∈ c.target) (q r : Covector M) :
    pair g q r (c.symm y) =
      Geometric.pair (metricMatrix c g) y (entries c q y) (entries c r y) := by
  have he : pair g q r (c.symm y) =
      Chart.cometric (Atlas.coefficients c g) y (Green.chartCovector c q y)
        (Green.chartCovector c r y) := by
    rw [Chart.cometric,← Green.sharp_coords hg hc hy]
    obtain ⟨p,hp,rfl⟩ := c.surjOn hy
    rw [Atlas.vectorCoords_apply hc hp,Green.chartCovector,c.left_inv hp,
      ContinuousLinearMap.comp_apply]
    exact (congrArg (q p) ((Atlas.differential hc hp).symm_apply_apply (Green.sharp g r p))).symm
  rw [he,(hg.chart_metric hc).cometric_sum hy (e₀).toBasis,Harmonic.gram_metricMatrix]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_apply]
  rfl

omit [IsManifold I ∞ M] in
theorem test_entries (hc : c ∈ maximalAtlas I ∞ M) (t : tests M)
    (φ : 𝓓(target c,ℝ)) (he : EqOn (t.val ∘ c.symm) φ c.target)
    {y : X} (hy : y ∈ c.target) :
    entries c (mvfderiv I t.val) y = Geometric.differential φ y :=
  (Green.LogLapse.gradient_entries hc t.property.1 hy
    ((c.open_target.eventually_mem hy).mono fun _ hz => (he hz).symm)).symm

omit [IsManifold I ∞ M] in
theorem transfer_test (hc : c ∈ maximalAtlas I ∞ M) (t : tests M)
    (hs : tsupport t.val ⊆ c.source) :
    ∃ φ : 𝓓(target c,ℝ), EqOn (t.val ∘ c.symm) φ c.target := by
  obtain ⟨hd,hk,ht⟩ := Green.LogLapse.extend_chart c.symm
    (contMDiffOn_symm_of_mem_maximalAtlas hc) t.property.1 t.property.2 hs
  refine ⟨⟨_,hd.contDiff,hk,ht.trans (image_subset_iff.mpr fun _ hy => c.map_source (hs hy))⟩,
    fun _ hy => (indicator_of_mem hy _).symm⟩

variable [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) (b : A.Energy)

theorem energy_local (hc : c ∈ maximalAtlas I ∞ M) :
    LocalSobolev (target c) 1 (b.value ∘ c.symm) := by
  have hu := Green.Energy.hasH1Loc b isOpen_univ
  obtain ⟨h₁,h₂⟩ := hu.chartL2 hc (subset_univ _)
  exact local_of_gradient h₁ (fun K hK hk => memLp_piLp_iff.mpr fun i => h₂ i K hK hk)
    (hu.toWeakDifferential.gradient hc (subset_univ _))

theorem energy_gradient (hc : c ∈ maximalAtlas I ∞ M) :
    gradient (target c) (b.value ∘ c.symm) =ᵐ[volume.restrict c.target]
      entries c (covector b) :=
  (A.energy_local b hc).gradient_unique
    ((Green.Energy.hasH1Loc b isOpen_univ).toWeakDifferential.gradient hc (subset_univ _))

end Curvature.Weighted.Elliptic.AtlasData
