import Curvature.Exterior.SymbolJets.Inputs
import Curvature.Exterior.ScaledPhase.Coefficients

/-!
# Comparing the actual and flat Hamiltonian inputs

For `st:fd094-2:symbol-jets`, hold time fixed and vary both position
and momentum. Cancellation of the momentum is an identity of maps, so
it persists at every derivative order.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.SymbolJets

open Einstein (Mat)
open Angular (Space)
open ScaledPhase (Pair)
open Optical.PositiveMaps (Input Output pack comparison Φ)
open Optical.JetProducts (jet nonneg)

set_option synthInstance.maxSize 3072

variable {Λ R R₀ S s L ε : ℝ} {m : ℕ} {d : ScaledPhase Λ R R₀ S} {z : Pair}

def flat : Pair → Input :=
  args (fun _ => 1) (fun _ => 1) (WithLp.sndL 2 ℝ Space Space)

def actual (d : ScaledPhase Λ R R₀ S) (s : ℝ) : Pair → Input :=
  args (d.G s ∘ WithLp.fstL 2 ℝ Space Space) (d.a s ∘ WithLp.fstL 2 ℝ Space Space)
    (WithLp.sndL 2 ℝ Space Space)

theorem flat_smooth (z : Pair) : ContDiffAt ℝ ∞ flat z :=
  args_smooth contDiffAt_const contDiffAt_const (WithLp.sndL 2 ℝ Space Space).contDiff.contDiffAt

theorem actual_smooth (hs : s ∈ d.J) (z : Pair) : ContDiffAt ℝ ∞ (actual d s) z :=
  args_smooth ((d.smooth_G.spatial hs).comp (WithLp.fstL 2 ℝ Space Space).contDiff).contDiffAt
    ((d.smooth_a.spatial hs).comp (WithLp.fstL 2 ℝ Space Space).contDiff).contDiffAt
    (WithLp.sndL 2 ℝ Space Space).contDiff.contDiffAt

theorem flat_mem (hΛ : 1 ≤ Λ) (hp : ‖z.snd‖ ∈ Icc (1/2:ℝ) 2) :
    flat z ∈ comparison Λ :=
  member Matrix.isSymm_one (identity_comparable hΛ) (by norm_num) hp

theorem actual_mem (hs : s ∈ d.J) (hp : ‖z.snd‖ ∈ Icc (1/2:ℝ) 2) :
    actual d s z ∈ comparison Λ :=
  member (d.h_symmetric hs z.fst).inv (d.G_bounds hs z.fst) (d.a_bounds hs z.fst) hp

theorem flat_value (z : Pair) : (Φ (flat z)).fst.fst = ‖z.snd‖ := by
  rw [flat, output (G := fun _ => 1) Matrix.isSymm_one]
  change 1 * √(Star.μ 1 z.snd) = _
  rw [Star.μ, euclideanOperator_one, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), one_mul]

theorem actual_value (hs : s ∈ d.J) (z : Pair) :
    (Φ (actual d s z)).fst.fst = d.symbol s z := by
  rw [actual, output (G := d.G s ∘ WithLp.fstL 2 ℝ Space Space) (x := z)
    (d.h_symmetric hs z.fst).inv]
  rfl

theorem flat_jet (m : ℕ) (hp : ‖z.snd‖ ≤ 2) :
    jet m flat z ≤ ‖(1 : Mat 3)‖ + (1 + 2) := by
  let P := WithLp.sndL 2 ℝ Space Space
  have hn : ‖P‖ ≤ 1 :=
    P.opNorm_le_bound zero_le_one fun w => (WithLp.norm_snd_le _ w).trans_eq (one_mul _).symm
  have hP : jet m P z ≤ 2 := (linear m P z).trans (max_le hp (hn.trans (by norm_num)))
  refine (args_jet (G := fun _ => 1) (a := fun _ => 1) (x := z)
    contDiffAt_const contDiffAt_const P.contDiff.contDiffAt m).trans ?_
  rw [constant, constant, Real.norm_eq_abs, abs_one]
  exact add_le_add le_rfl (add_le_add le_rfl hP)

def B (m : ℕ) (Λ L : ℝ) := PhaseInverse.C m Λ L + L

theorem B_pos (m : ℕ) (Λ : ℝ) (hl : 0 < L) : 0 < B m Λ L :=
  add_pos (PhaseInverse.C_pos m Λ hl) hl

theorem difference (hs : s ∈ d.J) (hl : 0 < L) (he : ε ≤ L)
    (hj : jet m (fun y => d.h s y - 1) z.fst +
      jet m (fun y => d.a s y - 1) z.fst ≤ L * ε) :
    jet m (actual d s - flat) z ≤ B m Λ L * ε := by
  let X := WithLp.fstL 2 ℝ Space Space
  have hG : ContDiff ℝ ∞ (fun y => d.G s y - 1) := (d.smooth_G.spatial hs).sub contDiff_const
  have ha : ContDiff ℝ ∞ (fun y => d.a s y - 1) := (d.smooth_a.spatial hs).sub contDiff_const
  have h₁ := PhaseInverse.defect isOpen_univ (h := d.h s) (d.smooth_h.spatial hs).contDiffOn
    (mem_univ z.fst) (d.h_symmetric hs _) (d.h_bounds hs _) d.ellipticity hl he
    ((le_add_of_nonneg_right nonneg).trans hj)
  have h₂ : jet m (fun y => d.a s y - 1) z.fst ≤ L * ε :=
    (le_add_of_nonneg_left nonneg).trans hj
  have hc := args_jet (x := z) (hG.comp X.contDiff).contDiffAt (ha.comp X.contDiff).contDiffAt
    (P := fun _ => 0) contDiffAt_const m
  rw [constant, norm_zero, add_zero] at hc
  rw [actual, flat, args_sub, sub_self, B, add_mul]
  exact hc.trans (add_le_add ((pre X (WithLp.norm_fst_le _) hG m z).trans h₁)
    ((pre X (WithLp.norm_fst_le _) ha m z).trans h₂))

def D (m : ℕ) (Λ L : ℝ) := B m Λ L * L + (‖(1 : Mat 3)‖ + (1 + 2))

theorem common_bound (m : ℕ) (Λ : ℝ) (hl : 0 < L) :
    ‖(1 : Mat 3)‖ + (1 + 2) ≤ D m Λ L :=
  le_add_of_nonneg_left (mul_nonneg (B_pos m Λ hl).le hl.le)

theorem actual_jet (hs : s ∈ d.J) (hl : 0 < L) (he : ε ≤ L)
    (hp : ‖z.snd‖ ≤ 2)
    (hj : jet m (fun y => d.h s y - 1) z.fst +
      jet m (fun y => d.a s y - 1) z.fst ≤ L * ε) :
    jet m (actual d s) z ≤ D m Λ L := by
  have ha := Optical.JetProducts.add (u := actual d s - flat) ((actual_smooth hs z).sub (flat_smooth z)) (flat_smooth z) m
  rw [sub_add_cancel] at ha
  exact ha.trans (add_le_add ((difference hs hl he hj).trans
    (mul_le_mul_of_nonneg_left he (B_pos m Λ hl).le)) (flat_jet m hp))

end Curvature.Exterior.SymbolJets
