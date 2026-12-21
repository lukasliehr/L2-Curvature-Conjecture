import Curvature.Heat.Scale.Operators

/-!
# Quadratic interpolation of a resolvent range

Lemma 49.3 (`st:fm062-1:scale`). The preimage is unique on
each fractional range. Its extended norm is infinite elsewhere.
The same pair gives the minimum formula, domain and sharp operator
estimate, including either zero endpoint bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology ComplexOrder InnerProductSpace
noncomputable section

namespace Curvature.Heat.Scale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsPositiveContraction R)
    (hi : Function.Injective R)
    {a b s t : ℝ}

open Interpolation (c c_pos)
open Classical in
def rangeNorm (s : ℝ) (x : H) : ℝ≥0∞ :=
  if h : ∃ y, power hR (s/2) y = x then ‖h.choose‖ₑ else ⊤

include hi
theorem rangeNorm_apply (hs : s ∈ Ioc (0:ℝ) 1) (y : H) :
    rangeNorm hR s (power hR (s/2) y) = ‖y‖ₑ := by
  have hp : s/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos hs.1,by linarith [hs.2]⟩
  have he : ∃ z, power hR (s/2) z = power hR (s/2) y := ⟨y,rfl⟩
  rw [rangeNorm,dif_pos he,power_injective hR hi hp he.choose_spec]

theorem interpolation (hs : s ∈ Ioo (0:ℝ) 1) (x : H) :
    (pair hR hi).size s x ^ 2 = ENNReal.ofReal (c s) * rangeNorm hR s x ^ 2 := by
  by_cases hx : x ∈ (power hR (s/2)).range
  · obtain ⟨y,hy⟩ := hx
    change power hR (s/2) y = x at hy
    subst x
    rw [rangeNorm_apply hR hi (show s ∈ Ioc (0:ℝ) 1 from ⟨hs.1,hs.2.le⟩),on_range hR hi hs]
  · have he : ¬∃ y, power hR (s/2) y = x := hx
    rw [off_range hR hi hs hx,rangeNorm,dif_neg he,ENNReal.top_pow (by decide : (2:ℕ) ≠ 0),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (c_pos hs)).ne']

end Curvature.Heat.Scale
