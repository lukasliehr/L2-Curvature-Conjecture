import Curvature.Weighted.Elliptic.Critical.Compact.Geometry
import Curvature.Weighted.Elliptic.Energy

/-!
# Uniform meaning and existence of the recovery constant

For `sc:weighted-elliptic:scalar-critical`, one common constant
bounds the local estimates for all chart pairs and all solutions.
For `st:fd016-2:central`, the stronger uniform version chooses the
constant before the metric and the potential from pointwise bounds.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic

open Hilbert.ManifoldEnergy (covector)
open Harmonic (metricMatrix volumeMeasure)
open Sobolev (classicalGradient axis)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {R Λ : ℝ} {C : ℝ≥0∞}


namespace CoreAtlas

variable (A : CoreAtlas M)

/-- All chart metrics and potentials with the same numerical bounds
on the prescribed buffers use the same coefficient. -/
structure UniformRecovery (R Λ M₁ M₀ : ℝ) (C : ℝ≥0∞) : Prop where
  one : 1 ≤ C
  finite : C < ⊤
  estimate : ∀ i : A.Index, ∀ {U : Region}, A.compactO R i ≤ U →
    ∀ {G : X → RicciCoordinates.Mat 3} {Z f u : X → ℝ},
      Geometric.WeakSolution U G Z f u → ContDiffOn ℝ ∞ Z U →
      Buffer.Comparable G (A.compactPlus R i) Λ →
      (∀ x ∈ A.compactPlus R i, ‖classicalGradient G x‖ ≤ M₁) →
      (∀ x ∈ A.compactPlus R i, |Z x| ≤ M₀) →
      Recovery.size U 2 (A.compactK R i) u ≤
        C * (eLpNorm f 2 (volume.restrict (A.compactPlus R i)) +
          Recovery.size U 1 (A.compactPlus R i) u)

theorem uniform_recovery {M₁ M₀ : ℝ} (hR : A.R₀ ≤ R) (hΛ : 1 ≤ Λ)
    (h₁ : 0 ≤ M₁) (h₀ : 0 ≤ M₀) : ∃ C, A.UniformRecovery R Λ M₁ M₀ C := by
  choose D hD hd he using fun i => Recovery.estimate (A.compactK_compact R i)
    (A.compactK_nonempty hR i) (A.compactK_inside hR i) hΛ h₁ h₀
  refine ⟨max 1 (⨆ i, D i),le_max_left _ _,max_lt ENNReal.one_lt_top (finite_iSup hd),?_⟩
  intro i U hu G Z f u hw hz hg hG hZ
  exact (he i hu hw hz hg hG hZ).trans
    (mul_le_mul_left ((le_iSup D i).trans (le_max_right _ _)) _)

end CoreAtlas

namespace AtlasData

variable (A : AtlasData hg) {V : M → ℝ}

/-- The bound concerns every weak solution on the chart. The ambient
chart remains the domain used to take weak derivatives. -/
structure RecoveryBound (V : M → ℝ) (R : ℝ) (C : ℝ≥0∞) : Prop where
  one : 1 ≤ C
  finite : C < ⊤
  estimate : ∀ i : A.Index, ∀ {f u : X → ℝ},
    Geometric.WeakSolution (target (A.chart i)) (metricMatrix (A.chart i) g)
      (V ∘ (A.chart i).symm) f u →
    Recovery.size (target (A.chart i)) 2 (A.compactK R i) u ≤ C *
      (eLpNorm f 2 (volume.restrict (A.compactPlus R i)) +
        Recovery.size (target (A.chart i)) 1 (A.compactPlus R i) u)

theorem compact_comparable (hR : A.R₀ ≤ R) (i : A.Index) :
    Buffer.Comparable (metricMatrix (A.chart i) g) (A.compactPlus R i) A.Λ := by
  intro x hx v
  have ht := A.compactPlus_target hR i hx
  rw [Harmonic.metric_quadratic]
  exact (A.comparison i).bound _ ⟨_,(A.chart i).map_target ht,(A.chart i).right_inv ht⟩ v

variable [MeasurableSpace M] [BorelSpace M]

theorem recovery_of_uniform {M₁ M₀ : ℝ} (hV : A.Potential V) (hR : A.R₀ ≤ R)
    (hC : A.UniformRecovery R A.Λ M₁ M₀ C)
    (hd : ∀ i, ∀ x ∈ A.compactPlus R i, ‖classicalGradient (metricMatrix (A.chart i) g) x‖ ≤ M₁)
    (hz : ∀ i, ∀ x ∈ A.compactPlus R i, |V ((A.chart i).symm x)| ≤ M₀) :
    A.RecoveryBound V R C := by
  refine ⟨hC.one,hC.finite,fun i {_ _} hw =>
    hC.estimate i (A.compactO_target R i) hw ?_ (A.compact_comparable hR i) (hd i) (hz i)⟩
  exact contMDiffOn_iff_contDiffOn.mp
    (hV.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (A.atlas i)))

theorem recovery_exists (hV : A.Potential V) (hR : A.R₀ ≤ R) :
    ∃ C, A.RecoveryBound V R C := by
  have hh (i : A.Index) : ∃ B : ℝ, 0 ≤ B ∧
      (∀ x ∈ A.compactPlus R i, ‖classicalGradient (metricMatrix (A.chart i) g) x‖ ≤ B) ∧
      (∀ x ∈ A.compactPlus R i, |V ((A.chart i).symm x)| ≤ B) := by
    have hz : ContDiffOn ℝ ∞ (V ∘ (A.chart i).symm) (target (A.chart i)) :=
      contMDiffOn_iff_contDiffOn.mp
        (hV.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (A.atlas i)))
    obtain ⟨D,_,L,hD,_,_,hd,hl,_⟩ := Buffer.compact_bounds (A.compactPlus_compact R i)
      (A.compactPlus_target hR i) (Operator.chart_metric hg (A.atlas i)) hz
    exact ⟨max D L,hD.trans (le_max_left _ _),fun x hx => (hd x hx).trans (le_max_left _ _),
      fun x hx => (hl x hx).trans (le_max_right _ _)⟩
  choose B hb hd hl using hh
  have hp := Finset.sum_nonneg (s := Finset.univ) (f := B) (fun i _ => hb i)
  have he (i) := Finset.single_le_sum (f := B) (fun j _ => hb j) (Finset.mem_univ i)
  obtain ⟨C,hC⟩ := A.uniform_recovery hR A.one hp hp
  exact ⟨C,A.recovery_of_uniform hV hR hC (fun i x hx => (hd i x hx).trans (he i))
    (fun i x hx => (hl i x hx).trans (he i))⟩

end AtlasData
end Curvature.Weighted.Elliptic
