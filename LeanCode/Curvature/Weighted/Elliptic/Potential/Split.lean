import Curvature.Weighted.Elliptic.Potential.Pointwise
import Curvature.Weighted.Elliptic.Caps

/-!
# Splitting the physical measure at twice the end radius

Lemma 16.37 (`st:fd016-2:potential`). The cap and its weight
bound are independent of the metric and of the second form.
All chart estimates refer to the original end, not the support
of any localized representative.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.JacobiData
local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g k : BilinearField I M} {hg : IsRiemannian I g}
    (D : JacobiData M)

def tail := Green.endTail D.endChart (2*D.core.R₀)

theorem tail_open : IsOpen D.tail := Green.endTail_open _ _

theorem tail_mem {x : X} (hx : x ∈ exterior (2*D.core.R₀)) :
    x ∈ D.endChart.target :=
  (D.core.end_mem D.index).mpr ((by linarith [D.core.radius] : D.core.R₀ < 2*D.core.R₀).trans hx)

theorem tail_image :
    D.endChart '' D.tail = (exterior (2*D.core.R₀) : Set X) := by
  refine Subset.antisymm (image_subset_iff.mpr inter_subset_right) ?_
  intro x hx
  have ht := D.tail_mem hx
  refine ⟨D.endChart.symm x,?_,D.endChart.right_inv ht⟩
  refine ⟨D.endChart.map_target ht,?_⟩
  rwa [mem_preimage,D.endChart.right_inv ht]

theorem compl_cap : D.tailᶜ ⊆ Green.endCore D.core.ends (4*D.core.R₀) := by
  intro p hp h
  obtain ⟨i,hi,hx⟩ := mem_iUnion.mp h
  rw [D.index_eq i] at hi hx
  exact hp ⟨hi,(by linarith [D.core.radius] : 2*D.core.R₀ < 4*D.core.R₀).trans hx⟩

def capCost :=
  ENNReal.ofReal (D.Λ ^ (3/2:ℝ)) * (D.core.nc * volume (Metric.ball (0:X) 1) +
    volume (Metric.ball (0:X) (4*D.core.R₀+1)))

theorem capCost_finite : D.capCost < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top,measure_ball_lt_top⟩)

theorem cap_weight : ∃ W : ℝ, 1 ≤ W ∧ ∀ p ∈ D.tailᶜ, D.core.w p ≤ W := by
  obtain ⟨W,hW⟩ := (D.core.cap_compact (4*D.core.R₀)).bddAbove_image
    D.core.w_smooth.continuous.continuousOn
  exact ⟨max 1 W,le_max_left _ _,fun p hp => (hW ⟨p,D.compl_cap hp,rfl⟩).trans (le_max_right _ _)⟩

variable [MeasurableSpace M] [BorelSpace M]

theorem split (μ : Measure M) (f : M → ℝ) (hf : Continuous f) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm f p μ ≤ eLpNorm f p (μ.restrict D.tail) + eLpNorm f p (μ.restrict D.tailᶜ) := by
  have hm := D.tail_open.measurableSet
  have he : D.tail.indicator f + D.tailᶜ.indicator f = f := by
    funext y
    by_cases hy : y ∈ D.tail <;> simp [hy]
  have h := eLpNorm_add_le ((hf.aestronglyMeasurable (μ := μ)).indicator hm)
    (hf.aestronglyMeasurable.indicator hm.compl) hp
  rwa [he,eLpNorm_indicator_eq_eLpNorm_restrict hm,
    eLpNorm_indicator_eq_eLpNorm_restrict hm.compl] at h

namespace Member
variable {D} (h : D.Member hg k)

theorem cap_measure : h.atlas.μ D.tailᶜ ≤ D.capCost :=
  (measure_mono D.compl_cap).trans (h.atlas.cap_volume D.oneEnd _)

theorem cap_estimate {f : M → ℝ} {C : ℝ} (hf : ∀ p ∈ D.tailᶜ, ‖f p‖ ≤ C) (q : ℝ≥0∞) :
    eLpNorm f q (h.atlas.μ.restrict D.tailᶜ) ≤ D.capCost ^ q.toReal⁻¹ * ENNReal.ofReal C := by
  refine (eLpNorm_le_of_ae_bound ((ae_restrict_mem D.tail_open.measurableSet.compl).mono
    fun p hp => hf p hp)).trans ?_
  rw [Measure.restrict_apply_univ]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow h.cap_measure (by positivity)) _

theorem tail_estimate (f : M → ℝ) (q : ℝ≥0∞) :
    eLpNorm f q (h.atlas.μ.restrict D.tail) ≤ ENNReal.ofReal (D.Λ ^ (3/(2*q.toReal))) *
      eLpNorm (f ∘ D.endChart.symm) q (vol (exterior (2*D.core.R₀))) := by
  have hc : Green.Comparison g D.endChart D.tail D.Λ :=
    (h.comparison (.inl D.index)).mono inter_subset_left
  have he := (hc.scalar hg (D.core.end_atlas D.index) D.tail_open.measurableSet.nullMeasurableSet f q).1
  rw [D.tail_image] at he
  exact he

end Member
end Curvature.Weighted.Elliptic.JacobiData
