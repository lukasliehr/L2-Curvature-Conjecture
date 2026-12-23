import Curvature.Wave.Normal.WeakSystem

/-!
# Smooth solutions of the first-order normal wave system

For `st:fd160-1:normal-system`. The position row gives `P = ∂_tu`. The invertible h-block and the
commuting mixed partials give `∂_t(Q - D_xu) = 0` up to the caps, so the constraint is constant
on every vertical interval in a relatively open domain. This holds for every source in the row
of P.
-/

open Filter Matrix Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.Normal.NormalMetric

variable {a b Λ : ℝ} (N : NormalMetric a b Λ) {W : Set (Point 3)} {U G : Point 3 → Eucl 5}

/-- The first-order equation on a relatively open part of the closed slab, with the time
derivative within the interval. -/
def Solves (W : Set (Point 3)) (U G : Point 3 → Eucl 5) : Prop :=
  ∀ p ∈ part a b W, N.system.A₀ p (timeD a b U p) + (∑ j, N.system.A j p (dx U j p)) +
    N.system.B p (U p) = G p

/-- On `[0,T]` this is the equation of `st:wave:system-setting`. -/
theorem solves_zero {T : ℝ} (N : NormalMetric 0 T Λ) :
    N.Solves W U G ↔ N.system.Solves T (part 0 T W) U G := Iff.rfl

theorem h_injective {p : Point 3} (hp : p ∈ strip a b) {z : Fin 3 → ℝ} (h : N.h p *ᵥ z = 0) :
    z = 0 := by
  have hb := (N.h_bounds hp (WithLp.toLp 2 z)).1
  rw [show (WithLp.toLp 2 z : Eucl 3).ofLp = z from rfl,h,dotProduct_zero] at hb
  have hl : 0 < 1/2 * Λ ^ (-(5/2:ℝ)) := mul_pos (by norm_num) (Real.rpow_pos_of_pos N.pos _)
  have hz : ‖(WithLp.toLp 2 z : Eucl 3)‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hb hl
  exact congrArg WithLp.ofLp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm hz (sq_nonneg _))))

section Rows

variable (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U (part a b W)) {p : Point 3}
  (hp : p ∈ part a b W)
include hW hU hp

include N in
theorem component_time (i : Fin 5) : timeD a b (fun q => U q i) p = timeD a b U p i :=
  ((EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt p.1
    (timeD_has hW (hU.differentiableOn (by simp)) hp)).derivWithin (uniqueDiffOn_Icc N.lt _ hp.1.1)

omit N in
theorem component_dx (i : Fin 5) (k : Fin 3) : dx (fun q => U q i) k p = dx U k p i :=
  ((EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
    (dx_has hW (hU.differentiableOn (by simp)) hp k)).deriv

variable (h : N.Solves W U G)
include h

/-- The position row. -/
theorem row_position (hG : G p 0 = 0) : timeD a b (fun q => U q 0) p = U p 1 := by
  have h₀ := congrArg (fun z : Eucl 5 => z 0) (h p hp)
  have hs : (∑ j, N.system.A j p (dx U j p)) 0 = 0 := by
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => (flux_mulVec (N.h p j) (dx U j p).ofLp).1
  change (mass (N.μ p) (N.h p) *ᵥ (timeD a b U p).ofLp) 0 + (∑ j, N.system.A j p (dx U j p)) 0 +
    (low (timeD a b N.μ p) (fun j => N.divh j p) *ᵥ (U p).ofLp) 0 = G p 0 at h₀
  rw [(mass_mulVec _ _ _).1,hs,(low_mulVec _ _ _).1,hG,add_zero] at h₀
  rw [N.component_time hW hU hp]
  exact add_neg_eq_zero.mp h₀

/-- The rows of Q give `∂_tQ = D_xP`. -/
theorem rows_gradient (hG : ∀ i : Fin 3, G p i.succ.succ = 0) (k : Fin 3) :
    timeD a b (fun q => U q k.succ.succ) p = dx (fun q => U q 1) k p := by
  let z : Fin 3 → ℝ := fun k => timeD a b U p k.succ.succ - dx U k p 1
  have hz : N.h p *ᵥ z = 0 := by
    funext i
    have h₀ := congrArg (fun z : Eucl 5 => z i.succ.succ) (h p hp)
    have hs : (∑ j, N.system.A j p (dx U j p)) i.succ.succ =
        -∑ j : Fin 3, N.h p i j * dx U j p 1 := by
      rw [WithLp.ofLp_sum,Finset.sum_apply,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine ((flux_mulVec (N.h p j) (dx U j p).ofLp).2.2 i).trans ?_
      rw [(N.h_symm ⟨hp.1.1,mem_univ _⟩).apply i j]
    change (mass (N.μ p) (N.h p) *ᵥ (timeD a b U p).ofLp) i.succ.succ +
      (∑ j, N.system.A j p (dx U j p)) i.succ.succ +
      (low (timeD a b N.μ p) (fun j => N.divh j p) *ᵥ (U p).ofLp) i.succ.succ =
        G p i.succ.succ at h₀
    rw [(mass_mulVec _ _ _).2.2 i,hs,(low_mulVec _ _ _).2.2 i,hG i,add_zero,
      ← sub_eq_add_neg,← Finset.sum_sub_distrib] at h₀
    have he : (N.h p *ᵥ z) i = ∑ k : Fin 3, (N.h p i k * (timeD a b U p).ofLp k.succ.succ -
        N.h p i k * dx U k p 1) := by
      change ∑ k : Fin 3, N.h p i k * z k = _
      exact Finset.sum_congr rfl fun k _ => mul_sub _ _ _
    exact he.trans h₀
  have hk := congrFun (N.h_injective ⟨hp.1.1,mem_univ _⟩ hz) k
  rw [N.component_time hW hU hp,component_dx hW hU hp]
  exact sub_eq_zero.mp hk

end Rows

/-- The constraint `Q - D_xu` of a smooth solution, whose source only has a component in the row
of P, is constant along vertical intervals, and `P = ∂_tu`. -/
theorem constraint (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U (part a b W)) (h : N.Solves W U G)
    (h₀ : ∀ p ∈ part a b W, G p 0 = 0) (h₂ : ∀ p ∈ part a b W, ∀ i : Fin 3, G p i.succ.succ = 0) :
    (∀ p ∈ part a b W, U p 1 = timeD a b (fun q => U q 0) p) ∧
    ∀ (x : Eucl 3) (I : Set ℝ), I.OrdConnected → (∀ t ∈ I, (t,x) ∈ part a b W) →
      ∀ s ∈ I, ∀ t ∈ I, ∀ k : Fin 3,
        U (s,x) k.succ.succ - dx (fun q => U q 0) k (s,x) =
          U (t,x) k.succ.succ - dx (fun q => U q 0) k (t,x) := by
  have hc (i : Fin 5) : ContDiffOn ℝ ∞ (fun q => U q i) (part a b W) :=
    (EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ).contDiff.comp_contDiffOn hU
  have hP : ∀ p ∈ part a b W, U p 1 = timeD a b (fun q => U q 0) p :=
    fun p hp => (N.row_position hW hU hp h (h₀ p hp)).symm
  refine ⟨hP,fun x I hI hx s hs t ht k => ?_⟩
  let f : Point 3 → ℝ := fun q => U q k.succ.succ - dx (fun q => U q 0) k q
  have hz (r : ℝ) (hr : r ∈ I) : HasDerivWithinAt (fun s => f (s,x)) 0 I r := by
    have hp := hx r hr
    have h₁ := timeD_has hW ((hc k.succ.succ).differentiableOn (by simp)) hp
    have h₃ := timeD_has hW ((smooth_dx N.lt hW (hc 0) k).differentiableOn (by simp)) hp
    have he : dx (fun q => U q 1) k (r,x) = dx (timeD a b fun q => U q 0) k (r,x) := by
      rw [dx_eq hW ((hc 1).differentiableOn (by simp)) hp,
        dx_eq hW ((smooth_timeD N.lt hW (hc 0)).differentiableOn (by simp)) hp,
        fderivWithin_congr (fun q hq => hP q hq) (hP _ hp)]
    rw [N.rows_gradient hW hU hp h (h₂ _ hp) k,he] at h₁
    rw [timeD_dx N.lt hW (hc 0) hp k] at h₃
    have hd := h₁.sub h₃
    rw [sub_self] at hd
    exact hd.mono fun r hr => (hx r hr).1.1
  have hb := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le hz
    (fun r _ => (norm_zero (E := ℝ)).le) ht hs
  rw [zero_mul] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

end Curvature.Wave.Normal.NormalMetric
