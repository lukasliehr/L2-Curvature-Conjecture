import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A continuous induction for the integrating factor

Lemma 18.7 (`st:wave:integrating-factor`). The energy inequality is local
in the ratio of two positive square roots. Continuity supplies an admissible
right neighbourhood at every time. One does not need a uniform mesh size.
-/

open Filter Set Topology

namespace Curvature.Wave

/-- Pass from the increment of a square to a local estimate for its root. -/
theorem root_increment {u v A B c : ℝ} (hu : 0 < u) (huv : u ≤ v) (hc : v ≤ c * u)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : v ^ 2 - u ^ 2 ≤ 2 * v ^ 2 * A + v * B) :
    v ≤ Real.exp (c ^ 2 * A) * u + c / 2 * B := by
  have hv := hu.le.trans huv
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hc 2) hA
  have h₂ := mul_le_mul_of_nonneg_right hc hB
  have hd : v ≤ (c ^ 2 * A + 1) * u + c / 2 * B := by
    apply le_of_mul_le_mul_left _ hu
    nlinarith only [sq_nonneg (v - u), h, h₁, h₂]
  exact hd.trans (add_le_add (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hu.le) le_rfl)

/-- A bound for the regularized root with increasing cumulative coefficients.
The right-neighbourhood argument allows coincident endpoints and zero forcing. -/
theorem root_comparison {a b c : ℝ} {U A B : ℝ → ℝ} (hc : 1 < c)
    (hU : ContinuousOn U (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hB : ContinuousOn B (Icc a b)) (ha : A a = 0) (hb : B a = 0)
    (hp : ∀ t ∈ Icc a b, 0 < U t)
    (hu : MonotoneOn U (Icc a b)) (hα : MonotoneOn A (Icc a b))
    (hβ : MonotoneOn B (Icc a b))
    (hstep : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      U t ^ 2 - U s ^ 2 ≤ 2 * U t ^ 2 * (A t - A s) + U t * (B t - B s)) :
    ∀ t ∈ Icc a b, U t ≤ Real.exp (c ^ 2 * A t) * (U a + c / 2 * B t) := by
  let V := fun t => Real.exp (c ^ 2 * A t) * (U a + c / 2 * B t)
  let S := {t | U t ≤ V t}
  have hV : ContinuousOn V (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hA)).mul
      (continuousOn_const.add (continuousOn_const.mul hB))
  have hs : IsClosed (S ∩ Icc a b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le hU hV
  have h0 : a ∈ S := by simp [S, V, ha, hb]
  suffices Icc a b ⊆ S from fun _ ht => this ht
  apply hs.Icc_subset_of_forall_mem_nhdsWithin h0
  rintro s ⟨hprev, hsa, hsb⟩
  have hs' : s ∈ Icc a b := ⟨hsa, hsb.le⟩
  have small : ∀ᶠ t in 𝓝[Icc a b] s, U t < c * U s :=
    (hU s hs').eventually (gt_mem_nhds (lt_mul_of_one_lt_left (hp s hs') hc))
  rw [← nhdsWithin_Ioc_eq_nhdsGT hsb]
  have sub : Ioc s b ⊆ Icc a b := fun _ h => ⟨hsa.trans h.1.le, h.2⟩
  filter_upwards [self_mem_nhdsWithin, small.filter_mono (nhdsWithin_mono s sub)] with t ht ht'
  have htI := sub ht
  have hAt : 0 ≤ A t := ha ▸ hα (left_mem_Icc.mpr (hsa.trans hsb.le)) htI htI.1
  have hBt := sub_nonneg.mpr (hβ hs' htI ht.1.le)
  have he : 1 ≤ Real.exp (c ^ 2 * A t) := Real.one_le_exp_iff.mpr (by positivity)
  have heq : Real.exp (c ^ 2 * (A t - A s)) * Real.exp (c ^ 2 * A s) =
      Real.exp (c ^ 2 * A t) := by rw [← Real.exp_add, mul_sub, sub_add_cancel]
  have hprev' : U s ≤ V s := hprev
  change U t ≤ V t
  calc
    _ ≤ Real.exp (c ^ 2 * (A t - A s)) * U s + c / 2 * (B t - B s) :=
      root_increment (hp s hs') (hu hs' htI ht.1.le) ht'.le
        (sub_nonneg.mpr (hα hs' htI ht.1.le)) hBt (hstep s hs' t htI ht.1.le)
    _ ≤ Real.exp (c ^ 2 * (A t - A s)) * V s +
        Real.exp (c ^ 2 * A t) * (c / 2 * (B t - B s)) :=
      add_le_add (mul_le_mul_of_nonneg_left hprev' (Real.exp_pos _).le)
        (le_mul_of_one_le_left (mul_nonneg (by linarith) hBt) he)
    _ = V t := by unfold V; rw [← mul_assoc, heq]; ring

end Curvature.Wave
