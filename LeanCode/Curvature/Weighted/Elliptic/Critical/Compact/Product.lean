import Curvature.Weighted.Elliptic.Critical.Compact.Ordered
import Curvature.Weighted.Elliptic.Arrays
import Curvature.Weighted.Multiplier

/-!
# Compact product bounds for the partition cutoffs

Step 2 of `sc:weighted-elliptic:scalar-critical`. On the compact
sets only the smooth derivatives of the original fixed partition
functions enter the constants. The output uses the whole-space
weak derivatives of the actual zero-extended piece.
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


namespace Recovery

open Mixed (derivs subindices binomial mem_subindices)

variable {U : Region} {K : Set X} {u η z : X → ℝ} {α : Weighted.Index}

def localMultiplier (η : X → ℝ) (K : Set X) :=
  ∑ a : JetIndex 2, eLpNorm (derivs axis a.val η) ⊤ (volume.restrict K)

theorem localMultiplier_finite (hη : ContDiffOn ℝ ∞ η U) (hs : K ⊆ U) (hc : IsCompact K) :
    localMultiplier η K < ⊤ :=
  ENNReal.sum_lt_top.mpr (fun a _ => (Geometric.bounded_on_compact
    (Mixed.smooth_derivs axis hη U.isOpen a.val).continuousOn hs hc).2)

private def term (U : Region) (η u : X → ℝ) (α β : Weighted.Index) :=
  (binomial α β : ℝ) • (derivs axis (α-β) η • derivative U β u)

theorem local_product_partial (hu : LocalSobolev U 2 u) (hη : ContDiffOn ℝ ∞ η U)
    (hs : K ⊆ U) (hc : IsCompact K) (hα : degree α ≤ 2) :
    eLpNorm (productPartial U η u α) 2 (volume.restrict K) ≤
      4 * (localMultiplier η K * size U 2 K u) := by
  have he : productPartial U η u α = ∑ β ∈ subindices α, term U η u α β := by
    funext x
    rw [productPartial,Finset.sum_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [term,Pi.smul_apply,Pi.smul_apply',Nat.cast_smul_eq_nsmul]
  have hm (β) (hβ : β ∈ subindices α) :
      AEStronglyMeasurable (term U η u α β) (volume.restrict K) := by
    have hh := (degree_mono (mem_subindices.mp hβ)).trans hα
    have hd := (hu.partial_local hh K hs hc).1
    have hη' := (Geometric.bounded_on_compact
      (Mixed.smooth_derivs axis hη U.isOpen (α-β)).continuousOn hs hc).1
    exact (hη'.smul hd).const_smul _
  have hb (β) (hβ : β ∈ subindices α) :
      eLpNorm (term U η u α β) 2 (volume.restrict K) ≤
        ENNReal.ofReal (binomial α β) * (localMultiplier η K * size U 2 K u) := by
    have hh := (degree_mono (mem_subindices.mp hβ)).trans hα
    have hd := (hu.partial_local hh K hs hc).1
    have hi : degree (α-β) ≤ 2 :=
      (degree_mono (show α-β ≤ α from fun i => Nat.sub_le _ _)).trans hα
    have hl := Finset.single_le_sum (f := fun a : JetIndex 2 =>
        eLpNorm (derivs axis a.val η) ⊤ (volume.restrict K)) (fun _ _ => zero_le)
      (Finset.mem_univ (⟨α-β,mem_indices.mpr hi⟩ : JetIndex 2))
    rw [term,eLpNorm_const_smul,Real.enorm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_right ((eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hd
      (derivs axis (α-β) η)).trans (mul_le_mul' hl (partial_le hu hs hc hh))) _
  rw [he]
  refine (eLpNorm_sum_le hm (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    ((Finset.sum_le_sum hb).trans ?_)
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _),
    Wave.Multipliers.total_binomial]
  apply mul_le_mul_left
  rw [← ENNReal.ofReal_ofNat (n := 4)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hα).trans_eq
    (by norm_num))

theorem local_product (hu : LocalSobolev U 2 u) (hη : ContDiffOn ℝ ∞ η U)
    (hs : K ⊆ U) (hc : IsCompact K) (hz : LocalSobolev ⊤ 2 z)
    (he : EqOn z (fun x => η x • u x) U) :
    size ⊤ 2 K z ≤ wordFactor 2 * (4 * localMultiplier η K) * size U 2 K u := by
  rw [mul_assoc,mul_assoc]
  refine size_of_partials hz (subset_univ K) hc (fun a => ?_)
  have ha := mem_indices.mp a.property
  have h : derivative ⊤ a.val z =ᵐ[vol U] productPartial U η u a.val :=
    (hz.derivative_restrict (le_top : U ≤ ⊤) ha).symm.trans
      (((hz.restrict (le_top : U ≤ ⊤)).derivative_congr
        ((ae_restrict_mem U.isOpen.measurableSet).mono fun _ hx => he hx) a).trans
          (hu.product_formula hη ha))
  rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hs h)]
  exact local_product_partial hu hη hs hc ha

end Recovery

namespace CoreAtlas
variable (A : CoreAtlas M)

def partitionCost (R : ℝ) :=
  ∑ i : A.Index, Recovery.wordFactor 2 *
    (4 * Recovery.localMultiplier (A.ζ i ∘ (A.chart i).symm) (A.compactK R i))

theorem compactK_in_chart (R : ℝ) (i : A.Index) :
    A.compactK R i ⊆ (A.chart i).target := by
  cases i with
  | inl i => exact fun _ hx => (A.end_mem i).mpr ((A.innerRadius_mem i).1.trans_le hx.1)
  | inr i =>
    exact (Metric.closedBall_subset_ball (by norm_num : (2:ℝ) < 3)).trans (A.core_target i).symm.subset

theorem partitionCost_finite (R : ℝ) : A.partitionCost R < ⊤ :=
  ENNReal.sum_lt_top.mpr fun i _ =>
    ENNReal.mul_lt_top (Recovery.wordFactor_finite _)
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (Recovery.localMultiplier_finite
        (U := target (A.chart i)) (A.cutoff_smooth i) (A.compactK_in_chart R i)
        (A.compactK_compact R i)))

theorem compact_product (hR : A.R₀ ≤ R) {u : M → ℝ} (hu : LocalScalar 2 u) (i : A.Index) :
    Recovery.size ⊤ 2 (A.compactK R i) (A.scalarPiece u i) ≤
      A.partitionCost R * Recovery.size (target (A.chart i)) 2 (A.compactK R i)
        (u ∘ (A.chart i).symm) := by
  refine (Recovery.local_product (hu _ (A.atlas i)) (A.cutoff_smooth i) (A.compactK_target hR i)
    (A.compactK_compact R i) (A.scalarPiece_local hu i)
    (fun _ hx => A.scalarPiece_on i u hx)).trans (mul_le_mul_left ?_ _)
  exact Finset.single_le_sum (f := fun j : A.Index => Recovery.wordFactor 2 *
    (4 * Recovery.localMultiplier (A.ζ j ∘ (A.chart j).symm) (A.compactK R j)))
    (fun _ _ => zero_le) (Finset.mem_univ i)

end CoreAtlas
end Curvature.Weighted.Elliptic
