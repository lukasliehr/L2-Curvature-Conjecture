import Curvature.Weighted.Elliptic.Potential.End

/-!
# Uniform mixed potential on the fixed atlas

Lemma 16.37 (`st:fd016-2:potential`). Choose the cap weight bound
and the real constant before introducing a metric or a second form.
All chart and scalar norms use the same physical representative.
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

def mixedCost (W : ℝ) :=
  (D.weightedEndCost + D.capCost ^ (1/2:ℝ) * ENNReal.ofReal (W * (D.Λ^2 * D.K₀^2))) +
  (D.fourthEndCost + D.capCost ^ (1/4:ℝ) * ENNReal.ofReal (D.Λ^2 * D.K₀^2))

theorem mixedCost_finite (W : ℝ) : D.mixedCost W < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨D.weightedEndCost_finite,ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) D.capCost_finite.ne) ENNReal.ofReal_lt_top⟩,
    ENNReal.add_lt_top.mpr ⟨D.fourthEndCost_finite,ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) D.capCost_finite.ne) ENNReal.ofReal_lt_top⟩⟩

variable [MeasurableSpace M] [BorelSpace M]

namespace Member
variable {D} (h : D.Member hg k)

theorem mixed_bound {W : ℝ} (hW : ∀ p ∈ D.tailᶜ, D.core.w p ≤ W) :
    h.atlas.centralYNorm (potential hg k) ≤ D.mixedCost W := by
  have hc := h.potential_smooth.continuous
  refine add_le_add ((D.split _ _ (D.core.w_smooth.continuous.mul hc)
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add h.weighted_end ?_))
    ((D.split _ _ hc (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans (add_le_add h.fourth_end ?_))
  · have hb (p : M) (hp : p ∈ D.tailᶜ) :
        ‖D.core.w p * potential hg k p‖ ≤ W * (D.Λ^2 * D.K₀^2) := by
      rw [Real.norm_of_nonneg (mul_nonneg (D.core.w_pos p).le (potential_nonneg ..))]
      exact mul_le_mul (hW p hp) (h.potential_bound p) (potential_nonneg ..)
        ((D.core.w_pos p).le.trans (hW p hp))
    simpa only [ENNReal.toReal_ofNat,one_div] using
      h.cap_estimate (f := D.core.w * potential hg k) hb 2
  · have hb (p : M) (_hp : p ∈ D.tailᶜ) :
        ‖potential hg k p‖ ≤ D.Λ^2 * D.K₀^2 :=
      (Real.norm_of_nonneg (potential_nonneg ..)).trans_le (h.potential_bound p)
    simpa only [ENNReal.toReal_ofNat,one_div] using h.cap_estimate (f := potential hg k) hb 4

theorem mixed : h.atlas.Mixed (potential hg k) := by
  obtain ⟨W,_,hW⟩ := D.cap_weight
  have he := ENNReal.add_lt_top.mp ((h.mixed_bound hW).trans_lt (D.mixedCost_finite W))
  exact ⟨h.Ge_bound.trans_lt ENNReal.ofReal_lt_top,h.potential_smooth,potential_nonneg _ _,
    ⟨(D.core.w_smooth.continuous.mul h.potential_smooth.continuous).aestronglyMeasurable,he.1⟩,
    ⟨h.potential_smooth.continuous.aestronglyMeasurable,he.2⟩⟩

end Member

theorem uniform_potential :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ {g : BilinearField I M} {hg : IsRiemannian I g}
      {k : BilinearField I M} (h : D.Member hg k),
      h.atlas.Mixed (potential hg k) ∧ h.atlas.Qg ≤ ENNReal.ofReal D.B ∧
      h.atlas.Bg ≤ ENNReal.ofReal (2*D.L₁) ∧
      (∀ p, 0 ≤ potential hg k p ∧ potential hg k p ≤ D.Λ^2 * D.K₀^2) ∧
      h.atlas.centralYNorm (potential hg k) ≤ ENNReal.ofReal P := by
  obtain ⟨W,_,hW⟩ := D.cap_weight
  refine ⟨1 + (D.mixedCost W).toReal,le_add_of_nonneg_right ENNReal.toReal_nonneg,
    fun {_ _ _} h => ⟨h.mixed,h.Qg_bound,h.Bg_bound,
      fun p => ⟨potential_nonneg ..,h.potential_bound p⟩,(h.mixed_bound hW).trans ?_⟩⟩
  rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (D.mixedCost_finite W).ne]
  exact le_add_self

end Curvature.Weighted.Elliptic.JacobiData
