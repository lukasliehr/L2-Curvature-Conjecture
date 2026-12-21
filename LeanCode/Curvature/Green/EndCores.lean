import Curvature.Green.CompactCaps
import Curvature.Weighted.ExteriorMetric

/-!
# Compact cores of comparable and weighted ends

Lemma `st:fd207-2:cores`. In the weighted case the uniform upper bound
holds on the whole exterior. The lower bound can start farther out,
while the compact core and closed tail retain the requested radius.
-/

open Filter Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Green

open Harmonic (X metricMatrix metric_quadratic)
open Weighted (MemWeighted exterior weightedNorm)
open Weighted.ExteriorMetric (deviation metric_bounds constant)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] {χ : OpenPartialHomeomorph M X} {R L Λ : ℝ}

/-- Interpret both tails using only the actual domain of the inverse chart. -/
theorem end_images (ht : χ.target = (exterior R : Set X)) (hL : R < L) :
    endCap χ L = (χ.symm '' (exterior L : Set X))ᶜ ∧
    closedTail χ L = χ.symm '' {y : X | L ≤ ‖y‖} := by
  constructor
  · apply congrArg compl
    ext x
    constructor
    · exact fun h => ⟨χ x, h.2, χ.left_inv h.1⟩
    rintro ⟨y, hy, rfl⟩
    have hm : y ∈ χ.target := ht.symm ▸ hL.trans hy
    exact ⟨χ.map_target hm, by rw [mem_preimage, χ.right_inv hm]; exact hy⟩
  · ext x
    constructor
    · exact fun h => ⟨χ x, h.2, χ.left_inv h.1⟩
    rintro ⟨y, hy, rfl⟩
    have hm : y ∈ χ.target := ht.symm ▸ hL.trans_le hy
    exact ⟨χ.map_target hm, by rw [χ.right_inv hm]; exact hy⟩

variable [ChartedSpace X M] {g : BilinearField I M}

theorem deviation_eq_metricArray (c : EndChart M) (g : BilinearField I M) :
    deviation (metricMatrix c.chart g) = c.metricArray g := by
  funext y
  apply PiLp.ext
  intro ij
  simp only [deviation, metricMatrix, Matrix.of_apply, EndChart.metricArray, EndChart.array,
    Initial.basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, Sobolev.axis,
    WithLp.ofLp_toLp]

variable [IsManifold I ∞ M]

theorem deviation_smooth (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (ht : χ.target = (exterior R : Set X)) :
    ContDiffOn ℝ ∞ (deviation (metricMatrix χ g)) (exterior R) := by
  refine contDiffOn_euclidean.mpr fun ij => ?_
  have h := (Atlas.smooth_entries_iff Initial.basis).mpr (hg.chart_metric hχ).smooth ij.1 ij.2
  simp only [Initial.basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
  rw [← ht]
  exact h.sub contDiffOn_const

variable [T2Space M] [ConnectedSpace M]

/-- Case (1), with the original two-sided comparison. -/
theorem comparable_cores (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (ht : χ.target = (exterior R : Set X)) (hk : IsCompact χ.sourceᶜ)
    (hc : hg.LengthComplete) (hR : 1 ≤ R) (hΛ : 1 ≤ Λ)
    (he : ∀ y ∈ exterior R, ∀ v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ Atlas.coefficients χ g y v v ∧
      Atlas.coefficients χ g y v v ≤ Λ * ‖v‖ ^ 2) (hL : R < L) :
    IsCompact (endCap χ L) ∧ IsClosed (closedTail χ L) ∧ ¬CompactSpace M := by
  exact (compact_caps hg hχ ht (zero_lt_one.trans_le hR) hL hΛ
    (fun y hy v => (he y (ht.le hy) v).2) le_rfl (fun y hy v => (he y hy v).1) hk hc).2

/-- Case (2), assuming just the finite multi-index norm on the full end. -/
theorem weighted_cores (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (ht : χ.target = (exterior R : Set X)) (hk : IsCompact χ.sourceᶜ)
    (hc : hg.LengthComplete) (hR : 1 ≤ R)
    (hm : MemWeighted (exterior R) 2 (-1/2) (deviation (metricMatrix χ g))) (hL : R < L) :
    IsCompact (endCap χ L) ∧ IsClosed (closedTail χ L) ∧ ¬CompactSpace M := by
  let a := constant * (weightedNorm (exterior R) 2 (-1/2) (deviation (metricMatrix χ g))).toReal
  let b := max 2 (1 + a)
  let r := max R (2 + 4 * a ^ 2)
  have he (y : X) (hy : y ∈ exterior R) := metric_bounds hR (deviation_smooth hg hχ ht) hm hy
  have hb : 2 ≤ b := le_max_left _ _
  have hr : R ≤ r := le_max_left _ _
  have hu (y : X) (hy : y ∈ χ.target) (v : X) :
      Atlas.coefficients χ g y v v ≤ b * ‖v‖ ^ 2 := by
    rw [← metric_quadratic]
    exact (he y (ht.le hy) v).2.1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hl (y : X) (hy : y ∈ exterior r) (v : X) :
      b⁻¹ * ‖v‖ ^ 2 ≤ Atlas.coefficients χ g y v v := by
    rw [← metric_quadratic]
    have hi : b⁻¹ ≤ 1 / 2 := by
      rw [← one_div b]
      exact one_div_le_one_div_of_le (by norm_num) hb
    exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans
      ((he y (hr.trans_lt hy) v).2.2 ((le_max_right _ _).trans (le_of_lt hy))).1
  exact (compact_caps hg hχ ht (zero_lt_one.trans_le hR) hL
    ((by norm_num : (1:ℝ) ≤ 2).trans hb) hu hr hl hk hc).2

/-- Specialization to the unit-radius atlas used on a leaf. -/
theorem endChart_cores (c : EndChart M) (hg : IsRiemannian I g) (hc : hg.LengthComplete)
    (hm : MemWeighted (exterior 1) 2 (-1/2) (c.metricArray g)) (hL : 1 < L) :
    IsCompact (endCap c.chart L) ∧ IsClosed (closedTail c.chart L) ∧ ¬CompactSpace M := by
  have hk : IsCompact c.chart.sourceᶜ := by rw [c.source, compl_compl]; exact c.compact
  rw [← deviation_eq_metricArray] at hm
  exact weighted_cores hg c.atlas c.target hk hc le_rfl hm hL

end Curvature.Green
