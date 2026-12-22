import Curvature.Exterior.RoundJets.Extension
import Curvature.Exterior.ScaledPhase.Symbols
import Curvature.Exterior.SymbolJets.Calculus

/-!
# Composing the Hamiltonian defect with a momentum

For `st:fd094-2:phase-value` the base variables are the point
and the two angular coordinates. The symbol sees a point and a
three-dimensional momentum. The two products have square-sum norms.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.PhaseValue

open Angular (Space ChartPlane)
open RoundJets (W)
open ScaledPhase (Pair B D M)
open Optical.JetProducts (jet)

variable {Λ R R₀ S t ε L K A : ℝ} {d : ScaledPhase Λ R R₀ S} {m : ℕ}

def factor (m : ℕ) (L K A : ℝ) :=
  Optical.JetProducts.C m * (3+K)^m * L + A

theorem factor_pos (m : ℕ) (hl : 1 ≤ L) (hk : 0 < K) (ha : 0 < A) :
    0 < factor m L K A := by
  have hc := zero_lt_one.trans_le (Optical.JetProducts.one_le m)
  have he := zero_lt_one.trans_le hl
  unfold factor
  positivity

theorem compose {w : W} {P : W → Space}
    (ht : t ∈ d.J) (hy : w.fst ∈ B) (hε : 0 ≤ ε) (hk : 0 < K) (ha : 0 < A)
    (hs : ∀ z : Pair, z.fst ∈ D → z.snd ∈ M →
      jet m (fun u : Pair => d.symbol t u - ‖u.snd‖) z ≤ L * ε)
    (hp : ContDiffAt ℝ ∞ P w) (hm : P w ∈ M) (hj : jet m P w ≤ K)
    (hn : jet m (fun u => ‖P u‖ - 1) w ≤ A * ε / R) :
    jet m (fun u : W => d.H t u.fst (P u) - 1) w ≤ factor m L K A * ε := by
  let Y := WithLp.fstL 2 ℝ Space ChartPlane
  let Z : W → Pair := fun u => WithLp.toLp 2 (Y u,P u)
  let F : Pair → ℝ := fun z => d.symbol t z - ‖z.snd‖
  have hz : ContDiffAt ℝ ∞ Z w := SymbolJets.pair_smooth Y.contDiff.contDiffAt hp
  have hne : (Z w).snd ≠ 0 := ScaledPhase.M_ne hm
  have hf : ContDiffAt ℝ ∞ F (Z w) := (d.symbols_smooth ht hne).1.sub
    ((WithLp.sndL 2 ℝ Space Space).contDiff.contDiffAt.norm ℝ hne)
  have hY : jet m Y w ≤ 3 := by
    refine (SymbolJets.linear m Y w).trans (max_le ?_ ?_)
    · exact hy.2.le.trans (by norm_num)
    · exact (Y.opNorm_le_bound zero_le_one fun u =>
        (WithLp.norm_fst_le Space u).trans_eq (one_mul _).symm).trans (by norm_num)
  have hZ : jet m Z w ≤ 3 + K :=
    (SymbolJets.pair Y.contDiff.contDiffAt hp m).trans (add_le_add hY hj)
  have hF := Optical.JetProducts.composition hf hz (by linarith : 1 ≤ 3+K)
    hZ (hs (Z w) (ScaledPhase.B_subset_D hy) hm)
  have hN : ContDiffAt ℝ ∞ (fun u => ‖P u‖ - 1) w :=
    (hp.norm ℝ (ScaledPhase.M_ne hm)).sub contDiffAt_const
  have he : (fun u : W => d.H t u.fst (P u) - 1) =
      F ∘ Z + (fun u => ‖P u‖ - 1) := by
    funext u
    change _ = d.H t u.fst (P u) - ‖P u‖ + (‖P u‖ - 1)
    ring
  rw [he]
  refine (Optical.JetProducts.add (hf.comp w hz) hN m).trans ?_
  rw [factor,add_mul,mul_assoc _ L]
  exact add_le_add hF (hn.trans (div_le_self (mul_nonneg ha.le hε) d.scale))

end Curvature.Exterior.PhaseValue
