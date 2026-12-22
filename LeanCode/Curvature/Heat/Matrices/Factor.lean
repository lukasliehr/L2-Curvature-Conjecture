import Curvature.Heat.Matrices.Windows

/-!
# Continuous factors for the two comparison matrices

Lemma 22.25 (`st:heat-b:matrices`). The companion cutoff inserts
the wider spectral window into the forward product. For the reverse
product divide the spectral symbol by the finite heat sum, keeping
the denominator bounded below on the whole compact resolvent interval.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Heat.Profiles

variable (p : Profiles) (C : Bands.Cutoff) {a : ℝ} {k : ℕ}

theorem norm_h_wide (j k : ℕ) : ‖p.h j * C.wide k‖ ≤ p.M j k := by
  apply (Symbol.norm_le (p.M_pos j k).le).mpr
  intro a ha
  rw [Symbol.val_mul,C.wide_val k ha,abs_mul,abs_of_nonneg (C.companion_range k a).1]
  by_cases hc : C.companion k a = 0
  · rw [hc,mul_zero]
    exact (p.M_pos j k).le
  exact (mul_le_of_le_one_right (abs_nonneg _) (C.companion_range k a).2).trans
    (p.h_window j (C.companion_mem k ha hc))

def Φ (k : ℕ) : Symbol where
  toFun r := C.band k r / max (1/2) (p.blockSum k r)
  continuous_toFun := (C.band k).continuous.div
    (continuous_const.max (p.blockSum k).continuous)
    (fun _ => (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)).ne')

theorem Φ_val (k : ℕ) (ha : 0 ≤ a) :
    Symbol.val (p.Φ C k) a = C.ψ k a / max (1/2) (Symbol.val (p.blockSum k) a) := by
  rw [← C.band_val k ha]
  rfl

theorem Φ_norm (k : ℕ) : ‖p.Φ C k‖ ≤ 2 := by
  apply (Symbol.norm_le (by norm_num : (0:ℝ) ≤ 2)).mpr
  intro a ha
  have hh : 1/2 ≤ max (1/2) (Symbol.val (p.blockSum k) a) := le_max_left _ _
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hh
  rw [p.Φ_val C k ha,abs_div,abs_of_nonneg (C.ψ_range k a).1,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [hh,(C.ψ_range k a).2]

theorem Φ_limit (k : ℕ) : Symbol.limit (p.Φ C k) = 0 := by
  have he : Symbol.limit (C.band k) = 0 := by
    simp only [Bands.Cutoff.band,Symbol.cutoff,Symbol.make_limit]
  change Symbol.limit (C.band k) / max (1/2) (Symbol.limit (p.blockSum k)) = 0
  rw [he,zero_div]

theorem Φ_mul (k : ℕ) : p.Φ C k * p.blockSum k = C.band k := by
  apply Symbol.ext
  intro a ha
  rw [Symbol.val_mul,p.Φ_val C k ha,C.band_val k ha]
  by_cases hc : C.ψ k a = 0
  · rw [hc,zero_div,zero_mul]
  have hw : C.companion k a ≠ 0 := by
    rw [C.companion_one (C.ψ_mem k ha hc)]
    exact one_ne_zero
  have hh := p.block_lower (C.companion_mem k ha hw)
  rw [max_eq_right hh,div_mul_cancel₀ _ (lt_of_lt_of_le
    (by norm_num : (0:ℝ) < 1/2) hh).ne']

end Curvature.Heat.Profiles
