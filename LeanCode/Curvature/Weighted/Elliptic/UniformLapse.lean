import Curvature.Weighted.Elliptic.UniformLapse.Result

/-!
# Uniform real mixed inverse and lapse

Lemma 16.39 (`st:fd016-2:lapse`). The inverse and the smooth
lapse use the very same potential class. The two real constants
are chosen before any metric or second form in the fixed atlas.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.JacobiData
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    (D : JacobiData M)

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
theorem uniform_lapse :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ {g : BilinearField I M}
      {hg : IsRiemannian I g} {k : BilinearField I M} (h : D.Member hg k),
      ∃ T : D.core.XSpace (-1/2) ≃L[ℝ] h.atlas.CentralSpace,
        (∀ x, h.atlas.centralRepr (T x) =ᵐ[h.atlas.μ] operator hg (potential hg k) (D.core.reprX x)) ∧
        (∀ y, ‖T.symm y‖ ≤ C * ‖y‖) ∧
        ∃ (y : h.atlas.CentralSpace) (n : M → ℝ),
          h.atlas.centralRepr y =ᵐ[h.atlas.μ] potential hg k ∧ ContMDiff I 𝓘(ℝ,ℝ) ∞ n ∧
          (fun p => 1 - n p) =ᵐ[h.atlas.μ] D.core.reprX (T.symm y) ∧
          (∀ p, c ≤ n p ∧ n p ≤ 1) ∧ ‖T.symm y‖ ≤ C := by
  obtain ⟨P,hP,hb⟩ := D.uniform_potential
  refine ⟨D.mixedCostAt P,D.margin P,D.mixedCostAt_one hP,D.margin_pos P,D.margin_le_one hP,?_⟩
  intro g hg k h
  have hB := (hb h).2.2.2.2
  obtain ⟨T,ht,hu,he,hn⟩ := h.mixed_lapse hP hB
  exact ⟨T,ht,hu,h.potentialClass,h.atlas.lapse h.mixed.potential,h.potentialClass_ae,
    h.atlas.lapse_smooth h.mixed.potential,he,
    fun p => ⟨h.lower hP hB p,h.atlas.lapse_le_one h.mixed.potential p⟩,hn⟩

end Curvature.Weighted.Elliptic.JacobiData
