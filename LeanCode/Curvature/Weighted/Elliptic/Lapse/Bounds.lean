import Curvature.Weighted.Elliptic.Lapse.Basic

/-!
# Height and end limits for the two central solutions

For `sc:weighted-elliptic:normalized-lapse`, the unweighted
pointwise bound uses the same constant as the central embedding.
A single sufficiently large radius works for both inverses.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

open Harmonic (laplacian volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "L" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}


namespace AtlasData

variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) {V f : M → ℝ} (hV : A.Potential V)

set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 520000


theorem centralValue_height (x : A.Space 2 (-1/2)) :
    A.height (-1/2) (A.centralValue x) ≤ A.centralCost A.Λ * ‖x‖ₑ := by
  have hh := (A.central_embedding (A.mem_repr le_rfl x)).exists.choose_spec.2.2.1
  rw [A.norm_eq x]
  refine le_trans ?_ hh
  exact le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))

theorem centralValue_vanishes (x : A.Space 2 (-1/2)) : A.Vanishes (A.centralValue x) :=
  A.toCoreAtlas.decay (by norm_num : (-1/2:ℝ) < 0) ((A.centralValue_height x).trans_lt
    (ENNReal.mul_lt_top (A.centralCost_finite _) enorm_lt_top))

theorem centralValue_bound (x : A.Space 2 (-1/2)) (p : M) :
    ‖A.centralValue x p‖ ≤ (A.centralCost A.Λ).toReal * ‖x‖ := by
  have hp : ‖A.centralValue x p‖ₑ ≤ A.height (-1/2) (A.centralValue x) := by
    refine le_iSup_of_le p (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr ?_))
    exact Real.one_le_rpow (A.w_one p) (by norm_num)
  simpa only [ENNReal.toReal_mul,toReal_enorm] using!
    ENNReal.toReal_mono (ENNReal.mul_ne_top (A.centralCost_finite _).ne enorm_lt_top.ne)
      (hp.trans (A.centralValue_height x))

theorem psi_bound (p : M) :
    A.psi hV p ≤ (A.centralCost A.Λ).toReal * ‖A.inverse A.zero_potential
      (A.sourceClass hV.weighted)‖ :=
  (le_abs_self _).trans (A.centralValue_bound _ p)

theorem psi_bounded : BddAbove (range (A.psi hV)) :=
  ⟨_,by rintro _ ⟨p,rfl⟩; exact A.psi_bound hV p⟩

theorem psi_le_sup (p : M) : A.psi hV p ≤ sSup (Set.range (A.psi hV)) :=
  le_csSup (A.psi_bounded hV) (mem_range_self p)

theorem psi_sup :
    sSup (Set.range (A.psi hV)) ≤ (A.centralCost A.Λ).toReal *
      ‖A.inverse A.zero_potential (A.sourceClass hV.weighted)‖ :=
  csSup_le (range_nonempty _) (by rintro _ ⟨p,rfl⟩; exact A.psi_bound hV p)

theorem psi_decay : A.Vanishes (A.psi hV) := A.centralValue_vanishes _

theorem correction_decay : A.Vanishes (A.correction hV) := A.centralValue_vanishes _

theorem lapse_limit (ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, 2*A.R₀ ≤ R ∧
    ∀ i, ∀ p ∈ Green.endTail (A.ends i) R, ‖A.lapse hV p - 1‖ < ε := by
  obtain ⟨R,hR,hh⟩ := A.correction_decay hV ε hε
  refine ⟨R,hR,fun i p hp => ?_⟩
  rw [lapse,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact hh i p hp

theorem error_zero_le (V : M → ℝ) (R : ℝ) : A.error 0 R ≤ A.error V R := by
  unfold error
  simp only [Pi.zero_apply,mul_zero]
  apply mul_le_mul_right
  exact add_le_add le_rfl (eLpNorm_mono (fun _ => by rw [norm_zero]; exact norm_nonneg _))

include hV in
theorem common_radius :
    ∃ R C D, A.R₀ ≤ R ∧ 7*A.error V R ≤ 1/2 ∧ 7*A.error 0 R ≤ 1/2 ∧
      A.RecoveryBound V R C ∧ A.RecoveryBound 0 R D := by
  obtain ⟨R,hR,ha⟩ := A.radius_exists hV
  obtain ⟨C,hC⟩ := A.recovery_exists hV hR
  obtain ⟨D,hD⟩ := A.recovery_exists A.zero_potential hR
  exact ⟨R,C,D,hR,ha,(mul_le_mul_right (A.error_zero_le V R) _).trans ha,hC,hD⟩

theorem psi_estimate {R : ℝ} {C : ℝ≥0∞}
    (hR : A.R₀ ≤ R) (ha : 7*A.error 0 R ≤ 1/2) (hC : A.RecoveryBound 0 R C) :
    (A.centralCost A.Λ).toReal * ‖A.inverse A.zero_potential (A.sourceClass hV.weighted)‖ ≤
      (A.centralCost A.Λ).toReal * (A.inverseCost A.Λ R C * (1+A.Hg+A.Sg*A.Hg)) *
        A.sourceSize V := by
  have hh := A.inverse_bound A.zero_potential hR ha hC (A.sourceClass hV.weighted)
  rw [A.sourceClass_size] at hh
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh ENNReal.toReal_nonneg

end AtlasData
end Curvature.Weighted.Elliptic
