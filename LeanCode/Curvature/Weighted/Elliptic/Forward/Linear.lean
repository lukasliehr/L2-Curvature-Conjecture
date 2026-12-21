import Curvature.Weighted.Elliptic.Energy
import Curvature.Weighted.Products.Localize

/-!
# Linearity and locality of the scalar operator

The weak coordinate partials use chosen functions. Thus each identity
between differential expressions is an almost everywhere identity.
This file supplies the algebra used for the forward estimate of
Theorem 16.25(1).
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Weighted
open Sobolev (HasWeakDeriv)
open Mixed (unitIndex)
open RicciCoordinates (Mat)

theorem LocalSobolev.add {Ω : Region} {s : ℕ} {u v : X → ℝ}
    (hu : LocalSobolev Ω s u) (hv : LocalSobolev Ω s v) :
    LocalSobolev Ω s (u+v) := by
  refine ⟨fun K hk hc => (hu.localL2 K hk hc).add (hv.localL2 K hk hc),fun α => ?_⟩
  refine ⟨_,?_,HasWeakDeriv.add (hu.weak α) (hv.weak α)⟩
  exact fun K hk hc => (hu.derivative_local α K hk hc).add (hv.derivative_local α K hk hc)

namespace Geometric
variable {Ω U : Region} {u v : X → ℝ}

theorem laplace_linear (g : X → Mat 3) (hu : LocalSobolev Ω 2 u)
    (hv : LocalSobolev Ω 2 v) (a b : ℝ) :
    laplace Ω g (a • u + b • v) =ᵐ[vol Ω] a • laplace Ω g u + b • laplace Ω g v := by
  have he (α : Index) (hα : degree α ≤ 2) :
      derivative Ω α (a • u + b • v) =ᵐ[vol Ω]
        a • derivative Ω α u + b • derivative Ω α v :=
    derivative_unique (HasWeakDeriv.add (HasWeakDeriv.smul (hu.partial hα) a)
      (HasWeakDeriv.smul (hv.partial hα) b))
  filter_upwards [ae_all_iff.mpr fun i => he (unitIndex i) (by simp),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => he (unitIndex i + unitIndex j) (by simp)]
      with x h₁ h₂
  simp only [laplace,hessian,gradient,WithLp.ofLp_toLp,h₁,h₂,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_add,Finset.sum_add_distrib,mul_sub,Finset.mul_sum]
  simp only [mul_left_comm]
  ring

theorem laplace_restrict (g : X → Mat 3) (hu : LocalSobolev Ω 2 u) (he : U ≤ Ω) :
    laplace U g u =ᵐ[vol U] laplace Ω g u := by
  filter_upwards [ae_all_iff.mpr fun i => hu.derivative_restrict he
      (α := unitIndex i) (by simp),ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      hu.derivative_restrict he (α := unitIndex i + unitIndex j) (by simp)] with x h₁ h₂
  simp only [laplace,hessian,gradient,WithLp.ofLp_toLp,h₁,h₂]

theorem laplace_vanish (g : X → Mat 3) (hu : LocalSobolev Ω 2 u) (he : U ≤ Ω)
    (hz : u =ᵐ[vol U] 0) : laplace Ω g u =ᵐ[vol U] 0 := by
  filter_upwards [ae_all_iff.mpr fun i => hu.vanish he hz (α := unitIndex i) (by simp),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hu.vanish he hz
      (α := unitIndex i + unitIndex j) (by simp)] with x h₁ h₂
  simp [laplace,hessian,gradient,h₁,h₂]

end Geometric

namespace Elliptic

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {u v : M → ℝ} {s : ℕ}

omit [IsManifold I ∞ M] in
theorem LocalScalar.add (hu : LocalScalar s u) (hv : LocalScalar s v) :
    LocalScalar s (u+v) := fun c hc => (hu c hc).add (hv c hc)

omit [IsManifold I ∞ M] in
theorem LocalScalar.const_smul (hu : LocalScalar s u) (a : ℝ) :
    LocalScalar s (a • u) := fun c hc => (hu c hc).const_smul a

omit [IsManifold I ∞ M] in
theorem LocalScalar.mul_smooth (hu : LocalScalar s u) {w : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ,ℝ) ∞ w) : LocalScalar s (fun p => w p * u p) :=
  fun c hc => (hu c hc).mul_smooth (contMDiffOn_iff_contDiffOn.mp (hw.comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas hc)))

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (V : M → ℝ)

theorem operator_linear (hu : LocalScalar 2 u) (hv : LocalScalar 2 v) (a b : ℝ) :
    operator hg V (a • u + b • v) =ᵐ[Harmonic.volumeMeasure hg]
      a • operator hg V u + b • operator hg V v := by
  apply Hilbert.ManifoldEnergy.ae_of_charts hg
  intro c hc
  have hw := (hu.const_smul a).add (hv.const_smul b)
  filter_upwards [operator_chart_any hg (V := V) hw c hc,operator_chart_any hg (V := V) hu c hc,
    operator_chart_any hg (V := V) hv c hc,
    Geometric.laplace_linear (Harmonic.metricMatrix c g) (hu c hc) (hv c hc) a b]
      with x hx hx₁ hx₂ hd
  change (operator hg V _ ∘ c.symm) x =
    a * (operator hg V u ∘ c.symm) x + b * (operator hg V v ∘ c.symm) x
  rw [hx,hx₁,hx₂]
  change -Geometric.laplace (target c) (Harmonic.metricMatrix c g)
    (a • (u ∘ c.symm) + b • (v ∘ c.symm)) x + V (c.symm x) *
      (a * u (c.symm x) + b * v (c.symm x)) = _
  rw [hd]
  simp only [Operator.localJ,Geometric.operator,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply]
  ring

theorem operator_add (hu : LocalScalar 2 u) (hv : LocalScalar 2 v) :
    operator hg V (u+v) =ᵐ[Harmonic.volumeMeasure hg] operator hg V u + operator hg V v := by
  simpa only [one_smul] using operator_linear hg V hu hv 1 1

theorem operator_smul (hu : LocalScalar 2 u) (r : ℝ) :
    operator hg V (r • u) =ᵐ[Harmonic.volumeMeasure hg] r • operator hg V u := by
  simpa only [zero_smul,add_zero] using operator_linear hg V hu hu r 0

theorem operator_potential (hu : LocalScalar 2 u) :
    operator hg V u =ᵐ[Harmonic.volumeMeasure hg] operator hg 0 u + V * u := by
  apply Hilbert.ManifoldEnergy.ae_of_charts hg
  intro c hc
  filter_upwards [operator_chart_any hg (V := V) hu c hc,operator_chart_any hg (V := 0) hu c hc]
    with x hx hy
  change (operator hg V u ∘ c.symm) x =
    (operator hg 0 u ∘ c.symm) x + V (c.symm x) * u (c.symm x)
  rw [hx,hy]
  simp only [Operator.localJ,Geometric.operator,Function.comp_apply,Pi.zero_apply,zero_mul,add_zero]

end Elliptic
end Curvature.Weighted
