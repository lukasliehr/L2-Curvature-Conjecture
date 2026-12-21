import Curvature.Wave.GeometricSetting

/-!
# Future cones for the coordinate wave metric

Lemma 18.15(0) (`sc:wave:flux-algebra`). Cauchy–Schwarz on the observer
complement also works for two parallel null vectors.
-/

open Matrix
open scoped Matrix
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d : ℕ} {G : Mat (d+1)} {X Y V W : Vec (d+1)}

def project (G : Mat (d+1)) (X Y : Vec (d+1)) := Y + pair G Y X • X

theorem project_orthogonal (hX : pair G X X = -1) (Y : Vec (d+1)) :
    pair G (project G X Y) X = 0 := by
  simp only [project,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hX]
  ring

theorem project_pair (h : Lorentz G) (hX : pair G X X = -1) (V W : Vec (d+1)) :
    pair G (project G X V) (project G X W) =
      pair G V W + pair G V X * pair G W X := by
  simp only [project,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    hX,pair_swap h.symm X W]
  ring

theorem project_nonneg (h : Lorentz G) (hX : pair G X X = -1) (V : Vec (d+1)) :
    0 ≤ pair G V V + pair G V X ^ 2 := by
  rw [sq,← project_pair h hX]
  by_cases hv : project G X V = 0
  · simp [hv]
  exact (orthogonal_positive h hX hv (project_orthogonal hX V)).le

theorem project_cauchy (h : Lorentz G) (hX : pair G X X = -1) (V W : Vec (d+1)) :
    (pair G V W + pair G V X * pair G W X)^2 ≤
      (pair G V V + pair G V X^2) * (pair G W W + pair G W X^2) := by
  obtain ⟨b,rfl,hb⟩ := adapted h hX
  have hh := hb.ortho.cauchy (project G (b 0) V) (project G (b 0) W)
  simp only [Observer.form_apply,project_orthogonal hX,mul_zero,add_zero,project_pair h hX] at hh
  simpa only [sq] using hh

theorem future_pair (h : Lorentz G) (hs : Spacelike G) (hv : Future G V) (hw : Future G W) :
    pair G V W ≤ 0 := by
  have hh := project_cauchy h (normal_unit h hs) V W
  have ha := mul_le_mul (add_le_of_nonpos_left hv.1 : pair G V V + pair G V (normal G)^2 ≤ _)
    (add_le_of_nonpos_left hw.1 : pair G W W + pair G W (normal G)^2 ≤ _)
    (project_nonneg h (normal_unit h hs) W) (sq_nonneg _)
  rw [← mul_pow] at ha
  have hl := le_of_sq_le_sq (hh.trans ha) (mul_pos_of_neg_of_neg hv.2 hw.2).le
  linarith only [hl]

private theorem strict_left (h : Lorentz G) (hs : Spacelike G) (hv : Future G V)
    (hw : Future G W) (ht : pair G V V < 0) : pair G V W < 0 := by
  have hh := project_cauchy h (normal_unit h hs) V W
  have he := mul_le_mul_of_nonneg_left
    (add_le_of_nonpos_left hw.1 : pair G W W + pair G W (normal G)^2 ≤ _)
    (project_nonneg h (normal_unit h hs) V)
  have hv' : pair G V V + pair G V (normal G)^2 < pair G V (normal G)^2 := by
    linarith only [ht]
  have hl := he.trans_lt (mul_lt_mul_of_pos_right hv' (sq_pos_of_ne_zero hw.2.ne))
  rw [← mul_pow] at hl
  apply lt_of_not_ge
  intro hle
  exact (hh.trans_lt hl).not_ge (pow_le_pow_left₀ (mul_pos_of_neg_of_neg hv.2 hw.2).le
    (le_add_of_nonneg_left hle) 2)

theorem future_pair_strict (h : Lorentz G) (hs : Spacelike G) (hv : Future G V)
    (hw : Future G W) (ht : pair G V V < 0 ∨ pair G W W < 0) : pair G V W < 0 := by
  rcases ht with ht | ht
  · exact strict_left h hs hv hw ht
  · rw [pair_swap h.symm]
    exact strict_left h hs hw hv ht

end Curvature.Wave.CoordinateMetric
