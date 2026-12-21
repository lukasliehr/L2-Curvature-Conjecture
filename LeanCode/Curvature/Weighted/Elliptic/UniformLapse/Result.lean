import Curvature.Weighted.Elliptic.UniformLapse.Inverse
import Curvature.Weighted.Elliptic.UniformLapse.Margin
import Curvature.Weighted.Elliptic.GraphRecovery
import Curvature.Weighted.Elliptic.Lapse

/-!
# Uniform estimates at a fixed potential budget

The mixed inverse in `st:fd016-2:lapse` is measured in the sum
of the original Hilbert norm and the fourth norms of the ordered
Hessians. Its source is the physical pair of norms.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.JacobiData
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g k : BilinearField I M} {hg : IsRiemannian I g}
    (D : JacobiData M) {P : ℝ}

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def fourthCost (P : ℝ) :=
  D.core.graphCost D.Λ (ENNReal.ofReal (2*D.L₁)) (ENNReal.ofReal P)
    (show (-1/2:ℝ) ∈ Ico (-1/2) 0 from ⟨le_rfl,by norm_num⟩)

omit [MeasurableSpace M] [BorelSpace M] in
theorem fourthCost_finite (P : ℝ) : D.fourthCost P < ⊤ :=
  D.core.graphCost_finite _ _ _ ENNReal.ofReal_lt_top

def mixedCostAt (P : ℝ) := D.graphInverseCost P (D.fourthCost P) * P

theorem mixedCostAt_one (hP : 1 ≤ P) : 1 ≤ D.mixedCostAt P :=
  one_le_mul_of_one_le_of_one_le (D.graphInverseCost_one _ _) hP

namespace Member
variable {D} (h : D.Member hg k)

theorem graph_budget (hB : h.atlas.centralYNorm (potential hg k) ≤ ENNReal.ofReal P) :
    h.atlas.GraphEstimate (potential hg k) (-1/2) (D.fourthCost P) :=
  fun {_} hu => h.atlas.graph_recovery_le h.mixed ⟨le_rfl,by norm_num⟩ h.Bg_bound
    (le_add_self.trans hB) ENNReal.ofReal_lt_top hu

def potentialClass : h.atlas.CentralSpace :=
  h.atlas.toCentral (u := potential hg k) ⟨h.mixed.weighted,h.mixed.fourth⟩

theorem potentialClass_ae :
    h.atlas.centralRepr h.potentialClass =ᵐ[h.atlas.μ] potential hg k := h.atlas.central_repr _

theorem potentialClass_norm (hP : 1 ≤ P)
    (hB : h.atlas.centralYNorm (potential hg k) ≤ ENNReal.ofReal P) :
    ‖h.potentialClass‖ ≤ P := by
  rw [← toReal_enorm,h.atlas.central_norm_of_ae h.potentialClass h.potentialClass_ae]
  exact ENNReal.toReal_le_of_le_ofReal (zero_le_one.trans hP) hB

theorem read_potential :
    h.atlas.centralRead h.potentialClass = h.atlas.sourceClass h.mixed.potential.weighted :=
  h.atlas.space_ext (((h.atlas.centralRead_repr _).trans h.potentialClass_ae).trans
    (h.atlas.sourceClass_repr _).symm)

theorem lower (hP : 1 ≤ P)
    (hB : h.atlas.centralYNorm (potential hg k) ≤ ENNReal.ofReal P) (p : M) :
    D.margin P ≤ h.atlas.lapse h.mixed.potential p :=
  (Real.exp_monotone (neg_le_neg (h.psi_upper hP hB p))).trans
    (h.atlas.lapse_lower h.mixed.potential p)

set_option maxHeartbeats 1700000 in
theorem mixed_lapse (hP : 1 ≤ P)
    (hB : h.atlas.centralYNorm (potential hg k) ≤ ENNReal.ofReal P) :
    ∃ T : D.core.XSpace (-1/2) ≃L[ℝ] h.atlas.CentralSpace,
      (∀ x, h.atlas.centralRepr (T x) =ᵐ[h.atlas.μ] operator hg (potential hg k) (D.core.reprX x)) ∧
      (∀ y, ‖T.symm y‖ ≤ D.mixedCostAt P * ‖y‖) ∧
      (fun p => 1 - h.atlas.lapse h.mixed.potential p) =ᵐ[h.atlas.μ]
        D.core.reprX (T.symm h.potentialClass) ∧
      ‖T.symm h.potentialClass‖ ≤ D.mixedCostAt P := by
  obtain ⟨T,ht,hb,he⟩ := h.mixed_lift hP hB (h.graph_budget hB) (D.fourthCost_finite P)
  have hc := zero_lt_one.trans_le (D.graphInverseCost_one P (D.fourthCost P))
  refine ⟨T,ht,fun y => (hb y).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hP) (norm_nonneg _)),?_,
    (hb _).trans (mul_le_mul_of_nonneg_left (h.potentialClass_norm hP hB) hc.le)⟩
  have hh := he h.potentialClass
  rw [h.read_potential] at hh
  exact (h.atlas.lapse_ae h.mixed.potential).trans hh.symm

end Member
end Curvature.Weighted.Elliptic.JacobiData
