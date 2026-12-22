import Curvature.Exterior.Momentum.Rays
import Curvature.Exterior.PhaseValue.Increment

/-!
# Phase defect at a fixed physical position

For `st:fd094-2:phase-value` use the initial affine identity throughout
the open parameter domain. At fixed spatial scale the time derivative
of the physical phase is the scaled Hamiltonian at time `t/R`.
-/

open Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.PhaseValue

open Momentum (domain open_domain)
open RoundJets (W Index omega)
open Optical.JetProducts (jet)

variable {Λ R R₀ S t b : ℝ} {w : W} {m : ℕ} (d : ScaledPhase Λ R R₀ S) (c : Index)

def ρ (t : ℝ) (w : W) :=
  d.u (t,R • w.fst,omega c w.snd) - t - ⟪R • w.fst,(omega c w.snd).val⟫

def rate (t : ℝ) (w : W) :=
  d.H (t/R) w.fst (d.p (t/R) w.fst (omega c w.snd)) - 1

theorem initial (hR : R₀ < R/2) (hw : w ∈ domain) : ρ d c 0 w = 0 := by
  have hr : R₀ < ‖R • w.fst‖ := by
    rw [norm_smul, Real.norm_of_nonneg d.scale_pos.le]
    refine hR.trans ?_
    rw [← mul_one_div]
    exact mul_lt_mul_of_pos_left (lt_trans (by norm_num) hw.1.1) d.scale_pos
  rw [ρ,d.affine _ hr,sub_zero,sub_self]

theorem smooth (hR : R₀ < R/2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × W => ρ d c z.1 z.2) (Icc 0 S ×ˢ domain) := by
  let F := fun z : ℝ × W => d.u (z.1,R • z.2.fst,omega c z.2.snd)
  have hp := Momentum.path_smooth (J := d.J)
    (d.smooth_ψ.mono (fun _ hz => ⟨hz.1,trivial⟩)) c
  have hf : ContDiffOn ℝ ∞ F (Icc 0 S ×ˢ domain) := by
    have h := hp.comp (f := fun z : ℝ × W => (z.1/R,z.2))
      ((contDiff_fst.div_const R).prodMk contDiff_snd).contDiffOn
      (show MapsTo _ (Icc 0 S ×ˢ domain) (d.J ×ˢ domain) from
        fun _ hz => ⟨d.unscaled_time hz.1,hz.2⟩)
    refine ((contDiffOn_const (c := R)).mul h).congr ?_
    intro z _
    simp only [Function.comp_apply,Momentum.path,ScaledPhase.ψ,mul_div_cancel₀ _ d.scale_pos.ne',
      mul_inv_cancel_left₀ d.scale_pos.ne',F]
  have h₀ : ContDiffOn ℝ ∞ (fun z : ℝ × W => F (0,z.2)) (Icc 0 S ×ˢ domain) :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_snd)
      (fun _ hz => ⟨left_mem_Icc.mpr d.time.1.le,hz.2⟩)
  refine ((hf.sub contDiffOn_fst).sub h₀).congr ?_
  intro z hz
  have he := initial d c hR hz.2
  rw [ρ,sub_zero,sub_eq_zero] at he
  change _ = F z - z.1 - d.u (0,R • z.2.fst,omega c z.2.snd)
  rw [he]
  rfl

theorem derivative (ht : t ∈ Ioo 0 S) (w : W) :
    HasDerivAt (fun r => ρ d c r w) (rate d c t w) t := by
  have ht' := Ioo_subset_Icc_self ht
  have h := (d.equation t ht' (R • w.fst) (omega c w.snd)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  rw [rate,d.p_eq (d.unscaled_time ht'),ScaledPhase.H,ScaledPhase.a,ScaledPhase.G,
    ScaledPhase.h,mul_div_cancel₀ _ d.scale_pos.ne']
  exact (h.sub (hasDerivAt_id' t)).sub_const ⟪R • w.fst,(omega c w.snd).val⟫

theorem phase (hR : R₀ < R/2) (hb : 0 ≤ b) (hw : w ∈ domain)
    (hu : ∀ r ∈ Ioo 0 S, jet m (rate d c r) w ≤ b) (ht : t ∈ Icc 0 S) :
    jet m (ρ d c t) w ≤ b :=
  increment_of_smooth open_domain hw d.time hb (fun _ hy => initial d c hR hy)
    (smooth d c hR) (fun _ hr y _ => derivative d c hr y) hu ht

end Curvature.Exterior.PhaseValue
