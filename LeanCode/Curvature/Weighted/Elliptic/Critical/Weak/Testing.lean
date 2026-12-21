import Curvature.Weighted.Elliptic.Critical.Weak.Charts

/-!
# Comparing the three energy integrals with a chart integral

Steps 2 and 5 of `sc:weighted-elliptic:scalar-critical`. A smooth
manifold test supported in one chart gives exactly the local weak
equation. The choice of representatives for energy-space values
and covectors is removed using almost everywhere identities.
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
    (A : AtlasData hg) (b : A.Energy)

def testing (V f : M → ℝ) (t : tests M) (p : M) :=
  pair g (covector b) (mvfderiv I t.val) p + V p * b.value p * t.val p - f p * t.val p

theorem testing_ae (V f : M → ℝ) (t : tests M) :
    let z := test A.sobolev t
    A.testing b V f t =ᵐ[A.μ] fun p =>
      pair g (covector b) (covector z) p + V p * b.value p * z.value p - f p * z.value p := by
  intro z
  filter_upwards [test_value A.sobolev t,test_covector A.sobolev t] with p hv hd
  simp only [testing,pair,z,hd,hv]

theorem testing_support (V f : M → ℝ) (t : tests M) :
    Function.support (A.testing b V f t) ⊆ tsupport t.val := by
  intro x hx
  by_contra hn
  have he := notMem_tsupport_iff_eventuallyEq.mp hn
  have hd : mvfderiv I t.val x = 0 :=
    (he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,ℝ))).trans (mvfderiv_const («I» := I) (0:ℝ))
  exact hx (by simp [testing,pair,hd,image_eq_zero_of_notMem_tsupport hn])

theorem testing_chart (V f : M → ℝ) (hc : c ∈ maximalAtlas I ∞ M) (t : tests M)
    (φ : 𝓓(target c,ℝ)) (he : EqOn (t.val ∘ c.symm) φ c.target) :
    A.testing b V f t ∘ c.symm =ᵐ[volume.restrict c.target]
      Geometric.integrand (target c) (metricMatrix c g) (V ∘ c.symm) (f ∘ c.symm)
        (b.value ∘ c.symm) φ := by
  filter_upwards [A.energy_gradient b hc,ae_restrict_mem c.open_target.measurableSet] with x hx hx'
  have ht : t.val (c.symm x) = φ x := he hx'
  rw [Function.comp_apply,testing,chart_pair hg hc hx',test_entries hc t φ he hx',
    Geometric.integrand,hx,ht]
  rfl

theorem testing_integral (V f : M → ℝ) (hc : c ∈ maximalAtlas I ∞ M)
    (t : tests M) (hs : tsupport t.val ⊆ c.source) (φ : 𝓓(target c,ℝ))
    (he : EqOn (t.val ∘ c.symm) φ c.target) (hi : Integrable (A.testing b V f t) A.μ) :
    (∫ p, A.testing b V f t p ∂A.μ) =
      ∫ x, Geometric.integrand (target c) (metricMatrix c g) (V ∘ c.symm) (f ∘ c.symm)
        (b.value ∘ c.symm) φ x ∂Geometric.measure (target c) (metricMatrix c g) := by
  have hs' := (A.testing_support b V f t).trans hs
  have hj := (Coarea.chart_integral e₀ hg hc (f := A.testing b V f t) hi.integrableOn).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (Function.support_subset_iff'.mp hs')] at hj
  rw [(Operator.chart_metric hg hc).integral]
  refine hj.trans (integral_congr_ae ?_)
  filter_upwards [A.testing_chart b V f hc t φ he] with y hy
  rw [Function.comp_apply] at hy
  rw [hy,Harmonic.gram_metricMatrix]
  rfl

theorem energy_test_integral (hc : c ∈ maximalAtlas I ∞ M)
    (t : tests M) (hs : tsupport t.val ⊆ c.source) (φ : 𝓓(target c,ℝ))
    (he : EqOn (t.val ∘ c.symm) φ c.target)
    (hp : Integrable (fun p => V p * b.value p * (test A.sobolev t).value p) A.μ)
    (hf : Integrable (fun p => f p * (test A.sobolev t).value p) A.μ) :
    let z := test A.sobolev t
    (∫ p, pair g (covector b) (covector z) p ∂A.μ) +
      (∫ p, V p * b.value p * z.value p ∂A.μ) - (∫ p, f p * z.value p ∂A.μ) =
      ∫ x, Geometric.integrand (target c) (metricMatrix c g) (V ∘ c.symm) (f ∘ c.symm)
        (b.value ∘ c.symm) φ x ∂Geometric.measure (target c) (metricMatrix c g) := by
  intro z
  have hd := (differential_bound b z).1
  have hi := ((hd.add hp).sub hf).congr (A.testing_ae b V f t).symm
  rw [← A.testing_integral b V f hc t hs φ he hi,integral_congr_ae (A.testing_ae b V f t)]
  exact (congrArg (· - _) (integral_add hd hp).symm).trans (integral_sub (hd.add hp) hf).symm

end Curvature.Weighted.Elliptic.AtlasData
