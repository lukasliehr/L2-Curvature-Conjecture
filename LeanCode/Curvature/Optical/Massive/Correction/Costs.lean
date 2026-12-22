import Curvature.Optical.Massive.Correction.Finish

/-!
# Constants for the corrected time estimate

Keep the output energy and the Fourier estimate on a common scale,
including when either the incoming size or the small parameter vanishes.
-/

open scoped ENNReal
noncomputable section

namespace Curvature.Optical.Massive.Correction

def scale (a I : ℝ) := 1 + 2 * I * a

def constant (a I b l k L : ℝ) :=
  k * (21*a + |l| * scale a I) + (L*2+1) * (b * (a + 4*scale a I))

variable {a I b l k L η m : ℝ} {w p U v e : ℝ≥0∞}

theorem scale_pos (ha : 0 ≤ a) (hi : 0 ≤ I) : 0 < scale a I :=
  add_pos_of_pos_of_nonneg zero_lt_one (by positivity)

theorem derivative_size (ha : 0 ≤ a) (hi : 0 ≤ I) (hm : 0 ≤ m) (hη : η ≤ 1)
    (hp : p ≤ ENNReal.ofReal m)
    (hw : w ≤ ENNReal.ofReal l * (p + ENNReal.ofReal (2*(I*η*(a*m))))) :
    w ≤ ENNReal.ofReal (|l| * scale a I * m) := by
  have hh : 2*(I*η*(a*m)) ≤ 2*I*a*m := by
    have := mul_le_of_le_one_left (show 0 ≤ 2*I*a*m by positivity) hη
    linarith only [this]
  rw [mul_assoc,ENNReal.ofReal_mul (abs_nonneg _),scale,add_mul,one_mul,
    ENNReal.ofReal_add hm (by positivity)]
  exact hw.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _))
    (add_le_add hp (ENNReal.ofReal_le_ofReal hh)))

theorem combine (ha : 0 ≤ a) (hi : 0 ≤ I) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hl : 0 ≤ L) (hm : 0 ≤ m) (hη : η ≤ 1)
    (hw : w ≤ ENNReal.ofReal (|l| * scale a I * m))
    (hu : U ≤ ENNReal.ofReal k * (21 * ENNReal.ofReal (a*m) + w))
    (hv : v ≤ ENNReal.ofReal (b*η*(a*m+4*scale a I*m)))
    (he : e ≤ (ENNReal.ofReal L * 2 + 1) * v) :
    U + e ≤ ENNReal.ofReal (constant a I b l k L * m) := by
  have ht := scale_pos ha hi
  have hh : b*η*(a*m+4*scale a I*m) ≤ b*(a+4*scale a I)*m := by
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb hη)
      (by positivity : 0 ≤ a*m+4*scale a I*m)).trans_eq ?_
    ring
  have h₁ : U ≤ ENNReal.ofReal (k * (21*a+|l| * scale a I) * m) := by
    rw [mul_assoc k,add_mul,mul_assoc 21,ENNReal.ofReal_mul hk,ENNReal.ofReal_add
      (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 21),
      ENNReal.ofReal_ofNat]
    exact hu.trans (mul_le_mul_right (add_le_add le_rfl hw) _)
  rw [constant,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add h₁ (he.trans ((mul_le_mul_right
    (hv.trans (ENNReal.ofReal_le_ofReal hh)) _).trans_eq ?_))
  rw [mul_assoc (L*2+1),ENNReal.ofReal_mul (by positivity : 0 ≤ L*2+1),
    ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_mul hl,
    ENNReal.ofReal_one,ENNReal.ofReal_ofNat]

end Curvature.Optical.Massive.Correction
