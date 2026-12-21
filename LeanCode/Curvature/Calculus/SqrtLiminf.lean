import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Square roots and lower limits

Part 20, `st:xb-208:sqrt-liminf`. The unbounded extended-real
identity also applies to an infinite lower limit. Only the passage
to real values needs an upper bound.
-/

open Filter
open scoped ENNReal Topology

namespace Curvature

variable {ι : Type*} {l : Filter ι} [l.NeBot]

theorem sqrt_liminf_ennreal (l : Filter ι) [l.NeBot] (u : ι → ℝ≥0∞) :
    (liminf u l) ^ (1 / 2 : ℝ) = liminf (fun j => (u j) ^ (1 / 2 : ℝ)) l := by
  have hm : Monotone fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ) :=
    fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num)
  exact hm.map_liminf_of_continuousAt u ENNReal.continuous_rpow_const.continuousAt

theorem sqrt_square_ennreal (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  simpa only [one_div,Nat.cast_ofNat] using
    (ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) x)

theorem toReal_sqrt_ennreal (x : ℝ≥0∞) :
    (x ^ (1 / 2 : ℝ)).toReal = Real.sqrt x.toReal := by
  rw [Real.sqrt_eq_rpow,ENNReal.toReal_rpow]

theorem bounded_liminf_ennreal {u : ι → ℝ≥0∞} {M : ℝ}
    (hu : ∀ᶠ i in l, u i ≤ ENNReal.ofReal M) :
    liminf u l < ⊤ ∧ (liminf u l).toReal = liminf (fun j => (u j).toReal) l := by
  refine ⟨?_,(ENNReal.liminf_toReal_eq ENNReal.ofReal_ne_top hu).symm⟩
  refine lt_of_le_of_lt ?_ (show ENNReal.ofReal M < ⊤ from ENNReal.ofReal_lt_top)
  apply liminf_le_of_le ⟨0, by simp⟩
  intro b hb
  obtain ⟨_,h,h'⟩ := (hb.and hu).exists
  exact h.trans h'

theorem sqrt_liminf_real {u : ι → ℝ} {M : ℝ}
    (h₀ : ∀ᶠ i in l, 0 ≤ u i) (hM : ∀ᶠ i in l, u i ≤ M) :
    Real.sqrt (liminf u l) = liminf (fun i => Real.sqrt (u i)) l :=
  Real.sqrt_monotone.map_liminf_of_continuousAt u Real.continuous_sqrt.continuousAt
    (IsBoundedUnder.isCoboundedUnder_ge ⟨M, hM⟩) ⟨0, h₀⟩

end Curvature
