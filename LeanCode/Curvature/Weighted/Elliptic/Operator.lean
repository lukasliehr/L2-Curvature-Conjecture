import Curvature.Weighted.Elliptic.Operator.Gluing
import Curvature.Weighted.ScalarWeak

/-!
# Scalar weak operator of a local H² class

Definition 16.20(3) (`st:weighted-elliptic-b:energy`). The
global class is characterized by the weak equation in every
chart. Agreement on a countable smooth cover is sufficient.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (axis)
open Harmonic (metricMatrix volumeMeasure)
local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {u V : M → ℝ} {c d : OpenPartialHomeomorph M X}

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

variable {f : M → ℝ} (hg : IsRiemannian I g)
    (hV : Green.LocalLp (volumeMeasure hg) univ 2 V) (hu : LocalScalar 2 u)

include hu in
omit [T2Space M] in
theorem operator_unique {ι : Type*} [Countable ι]
    (c : ι → OpenPartialHomeomorph M X) (hc : ∀ i, c i ∈ maximalAtlas I ∞ M)
    (hcover : ⋃ i, (c i).source = univ)
    (he : ∀ i, f ∘ (c i).symm =ᵐ[volume.restrict (c i).target] Operator.localJ g V u (c i)) :
    f =ᵐ[volumeMeasure hg] operator hg V u := by
  have hh := (ae_restrict_iUnion_iff (μ := volumeMeasure hg) (fun i => (c i).source)
    (fun p => f p = operator hg V u p)).mpr fun i =>
      (chart_ae hg (hc i)).mpr ((he i).trans (operator_chart_any hg hu (c i) (hc i)).symm)
  rwa [hcover,Measure.restrict_univ] at hh

include hV hu

theorem operator_weak (c : OpenPartialHomeomorph M X) (hc : c ∈ maximalAtlas I ∞ M) :
    Geometric.WeakSolution (target c) (metricMatrix c g) (V ∘ c.symm)
      (operator hg V u ∘ c.symm) (u ∘ c.symm) := by
  have hm := Operator.chart_metric hg hc
  have hv := (Operator.local_square_iff hg).mp hV c hc
  obtain ⟨he,hf⟩ := operator_in_chart hg hV hu c hc
  exact (hm.scalar_weak hv (hu c hc) hf).mpr (hm.ae_iff.mpr he.symm)

theorem operator_pairing (c : OpenPartialHomeomorph M X) (hc : c ∈ maximalAtlas I ∞ M)
    (φ : 𝓓(target c,ℝ)) :
    (∫ x, Geometric.pair (metricMatrix c g) x (gradient (target c) (u ∘ c.symm) x)
        (Geometric.differential φ x) ∂Geometric.measure (target c) (metricMatrix c g)) +
      (∫ x, V (c.symm x) * u (c.symm x) * φ x
        ∂Geometric.measure (target c) (metricMatrix c g)) =
      ∫ x, operator hg V u (c.symm x) * φ x
        ∂Geometric.measure (target c) (metricMatrix c g) :=
  (operator_weak hg hV hu c hc).split φ

theorem operator_weak_iff :
    (∀ c ∈ maximalAtlas I ∞ M, Geometric.WeakSolution (target c) (metricMatrix c g)
      (V ∘ c.symm) (f ∘ c.symm) (u ∘ c.symm)) ↔ f =ᵐ[volumeMeasure hg] operator hg V u := by
  constructor
  · intro h
    apply Hilbert.ManifoldEnergy.ae_of_charts hg
    intro c hc
    have hm := Operator.chart_metric hg hc
    have hv := (Operator.local_square_iff hg).mp hV c hc
    have hh := (hm.scalar_weak hv (hu c hc) (h c hc).source).mp (h c hc)
    have he : Operator.localJ g V u c =ᵐ[volume.restrict c.target] f ∘ c.symm :=
      hm.ae_iff.mp hh
    exact he.symm.trans (operator_chart hg hV hu c hc).symm
  · intro h c hc
    exact (operator_weak hg hV hu c hc).congr EventuallyEq.rfl
      ((chart_ae hg hc).mp (ae_restrict_of_ae h.symm)) EventuallyEq.rfl

theorem operator_congr {V' u' : M → ℝ}
    (hv : V =ᵐ[volumeMeasure hg] V') (he : u =ᵐ[volumeMeasure hg] u') :
    operator hg V u =ᵐ[volumeMeasure hg] operator hg V' u' := by
  have hV' : Green.LocalLp (volumeMeasure hg) univ 2 V' :=
    fun K hk hK => (hV K hk hK).ae_eq (ae_restrict_of_ae hv)
  apply (operator_weak_iff hg hV' (hu.congr he)).mp
  intro c hc
  exact (operator_weak hg hV hu c hc).congr
    ((chart_ae hg hc).mp (ae_restrict_of_ae hv)) EventuallyEq.rfl
    ((chart_ae hg hc).mp (ae_restrict_of_ae he))

end Curvature.Weighted.Elliptic
