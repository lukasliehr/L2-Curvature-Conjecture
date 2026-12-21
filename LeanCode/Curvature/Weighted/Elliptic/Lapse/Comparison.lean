import Curvature.Weighted.Elliptic.Lapse.Regularity
import Curvature.Weighted.Elliptic.Lapse.Exponential
import Curvature.Weighted.Elliptic.Lapse.Bounds
import Curvature.Weighted.Elliptic.LevelComparison

/-!
# Comparing the normalized lapse with its exponential barrier

For `sc:weighted-elliptic:normalized-lapse` apply the negative-set
comparison three times. Uniform end decay is preserved by the
exponential at zero and the difference with the normalized lapse.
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


theorem psi_nonneg (p : M) : 0 ≤ A.psi hV p := by
  refine A.level_comparison (U := 0) contMDiff_const (A.psi_smooth hV)
    (fun _ => le_rfl) (A.psi_decay hV) (fun x => ?_) p
  rw [A.psi_eq hV,Pi.zero_apply,zero_mul,add_zero]
  exact hV.nonneg _

theorem correction_nonneg (p : M) : 0 ≤ A.correction hV p :=
  A.level_comparison hV.smooth (A.correction_smooth hV) hV.nonneg (A.correction_decay hV)
    (fun x => (hV.nonneg x).trans_eq (A.correction_eq hV x).symm) p

theorem lapse_le_one (p : M) : A.lapse hV p ≤ 1 :=
  sub_le_self _ (A.correction_nonneg hV p)

theorem lapse_eq (p : M) : laplacian hg (A.lapse hV) p = V p * A.lapse hV p := by
  unfold lapse
  rw [Green.LapseEnergy.complement_laplacian hg (A.correction_smooth hV)]
  linarith only [A.correction_eq hV p]

theorem barrier_decay : A.Vanishes (A.lapse hV - Real.exp ∘ (-A.psi hV)) := by
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt (x := 0)) (ε/2) (half_pos hε)
  obtain ⟨R,hR,hr⟩ := A.lapse_limit hV _ (half_pos hε)
  obtain ⟨S,_,hs⟩ := A.psi_decay hV δ hδ
  refine ⟨max R S,hR.trans (le_max_left _ _),fun i p hp => ?_⟩
  have hx : max R S < ‖A.ends i p‖ := hp.2
  have hn := hr i p ⟨hp.1,(le_max_left R S).trans_lt hx⟩
  have hψ := hs i p ⟨hp.1,(le_max_right R S).trans_lt hx⟩
  have hh := he (x := -A.psi hV p) (by rwa [dist_zero_right,norm_neg])
  rw [Real.exp_zero,dist_comm] at hh
  rw [← dist_eq_norm] at hn
  change ‖A.lapse hV p - Real.exp (-A.psi hV p)‖ < ε
  rw [← dist_eq_norm]
  exact lt_of_le_of_lt (dist_triangle _ 1 _) ((add_lt_add hn hh).trans_eq (add_halves ε))

theorem barrier_equation (x : M) :
    -laplacian hg (A.lapse hV - Real.exp ∘ (-A.psi hV)) x +
      V x * (A.lapse hV x - Real.exp (-A.psi hV x)) =
      Real.exp (-A.psi hV x) * hg.differentialNorm (A.psi hV) x ^ 2 :=
  Barrier.comparison_eq hg (A.lapse_smooth hV) (A.psi_smooth hV)
    (A.lapse_eq hV) (A.psi_eq hV) x

theorem lapse_lower (p : M) : Real.exp (-A.psi hV p) ≤ A.lapse hV p := by
  apply sub_nonneg.mp
  refine A.level_comparison hV.smooth
    ((A.lapse_smooth hV).sub (Barrier.smooth (A.psi_smooth hV))) hV.nonneg
    (A.barrier_decay hV) (fun x => ?_) p
  exact (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)).trans_eq (A.barrier_equation hV x).symm

theorem lapse_margin (p : M) :
    0 < Real.exp (-sSup (range (A.psi hV))) ∧
    Real.exp (-sSup (range (A.psi hV))) ≤ Real.exp (-A.psi hV p) ∧
    Real.exp (-A.psi hV p) ≤ A.lapse hV p ∧ A.lapse hV p ≤ 1 :=
  ⟨Real.exp_pos _,Real.exp_le_exp.mpr (neg_le_neg (A.psi_le_sup hV p)),
    A.lapse_lower hV p,A.lapse_le_one hV p⟩

end AtlasData
end Curvature.Weighted.Elliptic
