import Curvature.Parabolic.Continuation.ForcingFive.Low
import Curvature.Parabolic.Continuation.ForcingFive.Pure

/-!
# The leading cost in the differentiated forcing

In `st:strip:forcing-five`, a term of weight six is a matrix
term. Either the coefficient is undifferentiated and supplies
the small factor, or at least two slope factors are present.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive

open Graph (Plane Field size deviation)
open Sobolev (directional classicalGradient Hs)
open Expansion (Term Letter Good)
open Threshold (Gstar Gstar_one Hstar Hstar_three E_le)

variable {R lo hi e : ℝ} {g k : Field} {t : Term} {n : ℕ}
    {r : Plane → ℝ} {u : H 9}
    (h : Data R lo hi g k) (hg : deviation g ≤ e) (he : 0 ≤ e) (he' : e ≤ 1/10)
    (hr : ContDiff ℝ ∞ r) (hu : ∀ x, Hs.realRepresentative u x = r x)
    (hp : ∀ x, ‖classicalGradient r x‖ ≤ e)

include h hg he he' hr hu hp

theorem top_term (s : ℝ) (hn : n ≤ 5) (ht : Good n t) (hw : t.weight = 6) :
    Estimate (t.value (fields g k) s r) (Hstar * Gstar^6 * e * seventh u) := by
  have he₁ : e ≤ 1 := by linarith
  have hH : 0 ≤ Hstar := (by norm_num : (0:ℝ) ≤ 3).trans Hstar_three
  have hG := zero_le_one.trans Gstar_one
  have h₇ := seventh_nonneg u
  have h₆ := ht.weight
  obtain ⟨hl,ha,hf,hlen⟩ := ht.top (by omega)
  obtain ⟨ij,hij⟩ := Option.ne_none_iff_exists'.mp hl
  have heq : (orders t.factors).length - 1 = t.partials.length := by
    rw [orders_full hf,hlen,Nat.add_sub_cancel]
  have hb := top_lengths hr hu he he₁ hp (ht.factors.trans (by omega)) hw
  rw [heq] at hb
  have hc := (Expansion.value_smooth hr (fields_smooth h) s t).continuous
  by_cases hz : t.partials = []
  · rw [hz,List.length_nil,pow_zero,mul_one] at hb
    refine ((hb.scale (show 0 ≤ 3*e by positivity)).dominate hc ?_).mono ?_
    · intro x
      apply term_le s x ((hp x).trans he₁)
      rw [hij,hz]
      exact matrix_small h hg he' ij s x (r x) (hp x)
    · calc
        _ ≤ Hstar * e * (Gstar^6 * seventh u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Hstar_three he) (by positivity)
        _ = _ := by ring
  · have hn' := List.length_pos_iff.mpr hz
    refine ((hb.scale hH).dominate hc ?_).mono ?_
    · intro x
      apply term_le s x ((hp x).trans he₁)
      rw [hij]
      refine (pure_bound h (hg.trans (by linarith)) ij _ ha ?_).trans
        (E_le hn' (ht.partials.trans hn))
      rw [packed_slope]
      exact (hp x).trans he₁
    · have hpow : e ^ t.partials.length ≤ e := by
        simpa using pow_le_pow_of_le_one he he₁ hn'
      calc
        _ ≤ Hstar * (Gstar^6 * e * seventh u) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) h₇) hH
        _ = _ := by ring

end Curvature.Parabolic.Continuation.ForcingFive
