import Curvature.Exterior.GraphLapse.Differentiated.Commutator
import Curvature.Exterior.SymbolJets.Calculus

/-!
# Pointwise differentiated lapse estimate

For `st:fd094-1:graph-lapse`, estimate the potential times
one plus the lapse defect before applying the labelled operator
formula. No division by the small parameter is needed.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Einstein (Mat)
open Interior (Space O J)
open GraphJets (word word_bound)
open Optical.JetProducts (jet nonneg term bilinear)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {r L K δ : ℝ} {a : Space → Mat 3} {b : Space → Space}
    {W w : Space → ℝ} {z : Space} {q : ℕ}

def sourceCost (q : ℕ) (L K : ℝ) := 2^q*L*(1+5*K)

theorem sourceCost_pos (q : ℕ) (hL : 1 ≤ L) (hK : 1 ≤ K) :
    0 < sourceCost q L K := by unfold sourceCost; positivity

theorem potential_product (hL : 1 ≤ L) (hK : 1 ≤ K) (hδ : δ ∈ Icc (0:ℝ) 1)
    (hW : ContDiffAt ℝ ∞ W z) (hw : ContDiffAt ℝ ∞ w z)
    (hW' : jet q W z ≤ L*δ) (hw' : jet q w z ≤ K*δ) :
    jet q (fun y => W y * (1+w y)) z ≤ 2^q*L*(1+K)*δ := by
  let c : Space → ℝ := fun _ => 1
  have hc : ContDiffAt ℝ ∞ c z := contDiffAt_const
  have hb : jet q (c+w) z ≤ 1+K := by
    refine (Optical.JetProducts.add hc hw q).trans (add_le_add ?_
      (hw'.trans (mul_le_of_le_one_right (zero_le_one.trans hK) hδ.2)))
    rw [show jet q c z = ‖(1:ℝ)‖ from SymbolJets.constant q 1 z,norm_one]
  have hQ : 2^q*‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ (2:ℝ)^q :=
    mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.opNorm_mul_le ..)
  have := hδ.1
  refine (bilinear (ContinuousLinearMap.mul ℝ ℝ) hW (hc.add hw) q).trans ?_
  exact (mul_le_mul (mul_le_mul hQ hW' nonneg (by positivity)) hb nonneg (by positivity)).trans_eq
    (by ring)

theorem differentiated (_hq : 1 ≤ q) (hL : 1 ≤ L) (hK : 1 ≤ K) (hδ : δ ∈ Icc (0:ℝ) 1)
    (ha : ContDiffOn ℝ ∞ a (O r)) (hb : ContDiffOn ℝ ∞ b (O r))
    (hW : ContDiffOn ℝ ∞ W (O r)) (hw : ContDiffOn ℝ ∞ w (O r))
    (he : ∀ y ∈ O r, J a b w y = W y * (1+w y)) (hz : z ∈ O r)
    (ha' : jet q a z ≤ L) (hb' : jet q b z ≤ L) (hW' : jet q W z ≤ L*δ)
    (hw' : jet q w z ≤ K*δ) (σ : Fin q → Fin 3) :
    ‖J a b (word σ w) z‖ ≤ sourceCost q L K * (δ + ‖iteratedFDeriv ℝ (q+1) w z‖) := by
  have hg : J a b w =ᶠ[𝓝 z] fun y => W y * (1+w y) :=
    (isOpen_ball.eventually_mem hz).mono he
  have h₀ : ‖word σ (J a b w) z‖ ≤ 2^q*L*(1+K)*δ := by
    refine (word_bound isOpen_ball (operator_smooth ha hb hw) hz σ).trans
      ((term (le_refl q)).trans ?_)
    rw [Optical.JetProducts.congr hg]
    exact potential_product hL hK hδ (hW.contDiffAt (isOpen_ball.mem_nhds hz))
      (hw.contDiffAt (isOpen_ball.mem_nhds hz)) hW' hw'
  rw [word_equation ha hb hw hz]
  refine (norm_sub_le ..).trans ?_
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (norm_nonneg (iteratedFDeriv ℝ (q+1) w z))) (by positivity))
  exact (add_le_add h₁ (commutator_bound hL hK hδ.1 ha hb hw hz ha' hb' hw' σ)).trans_eq
    (by unfold sourceCost; ring)

end Curvature.Exterior.GraphLapse
