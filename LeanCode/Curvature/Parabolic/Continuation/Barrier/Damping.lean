import Curvature.Parabolic.Continuation.Barrier.AtMaximum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential damping and the comparison inequality

For `st:zero-strip:barrier` both signs use the same damping. The
first and second spatial terms contribute two and four coordinate
bounds, respectively. Their sum is absorbed strictly.
-/

open Filter Metric Set
open scoped Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation.Barrier
open Graph (Plane Label hessian)

def damp (a K N σ t : ℝ) := σ * Real.exp (-(C K N * (t-a)))

theorem damp_abs (a K N t : ℝ) {σ : ℝ} (hσ : |σ| = 1) :
    |damp a K N σ t| = Real.exp (-(C K N * (t-a))) := by
  rw [damp,abs_mul,hσ,abs_of_pos (Real.exp_pos _),one_mul]

theorem damp_le {a K t : ℝ} (hK : 1 ≤ K) (N : ℝ) {σ : ℝ} (hσ : |σ| = 1) (ht : a ≤ t) :
    |damp a K N σ t| ≤ 1 := by
  rw [damp_abs _ _ _ _ hσ,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (C_pos hK _).le (sub_nonneg.mpr ht))

theorem damp_deriv (a K N σ t : ℝ) :
    HasDerivAt (damp a K N σ) (-(C K N) * damp a K N σ t) t := by
  have he := (((((hasDerivAt_id' t).sub_const a).const_mul (C K N)).neg).exp).const_mul σ
  convert! he using 1
  unfold damp
  simp only [Pi.neg_apply]
  ring

private theorem contradiction_at {K N c d w g H Z : ℝ}
    (hK : 1 ≤ K) (hz : 0 < Z) (hw : Z < c * w)
    (hd : 0 ≤ -(C K N) * c * w + c * d)
    (hI : |d - H| ≤ K * (|w| + g)) (h₁ : |c| * g ≤ 2 * (D N * Z))
    (h₂ : c * H ≤ 4 * (K * (D N * Z))) : False := by
  have hk := zero_lt_one.trans_le hK
  have hI' : c * (d-H) ≤ K * (c*w + |c| * g) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hI (abs_nonneg c)).trans_eq ?_
    rw [mul_left_comm (|c|) K,mul_add (|c|)]
    rw [← abs_mul,abs_of_pos (hz.trans hw)]
  have he := mul_le_mul_of_nonneg_left h₁ hk.le
  have hp := mul_pos hk (hz.trans hw)
  have hl := mul_le_mul_of_nonneg_left hw.le
    (mul_nonneg hk.le (zero_le_one.trans (D_one N)))
  unfold C at hd
  linarith only [hd,hI',he,h₂,hp,hl]

variable {a b K N M : ℝ} {Ω : Set Plane} {w dt : Label → ℝ} {A : Label → RicciCoordinates.Mat 2}

theorem Data.test (h : Data a b K N M Ω w dt A) {δ : ℝ} (hδ : 0 < δ)
    {t σ : ℝ} (ht : t ∈ Icc a b) (ha : a < t) {y : Plane} (hy : y ∈ Ω)
    (hp : Z N M δ y < damp a K N σ t * w (t,y))
    (hm : ∀ s ∈ Icc a b, ∀ x, damp a K N σ s * w (s,x) - Z N M δ x ≤
      damp a K N σ t * w (t,y) - Z N M δ y) : False := by
  have hmax (s) (hs : s ∈ Icc a b) :
      damp a K N σ s * w (s,y) ≤ damp a K N σ t * w (t,y) :=
    (sub_le_sub_iff_right _).mp (hm s hs y)
  have hd := time_test ha ht.2
    ((damp_deriv a K N σ t).hasDerivWithinAt.mul (h.time t ht y)) hmax
  have hz := Z_pos h.hM hδ N y
  obtain ⟨h₁,h₂⟩ := space_test (h.spatial t ht) (Z_smooth N M δ) (hm t ht)
    (h.posDef t ht y hy) (zero_le_one.trans h.hK) (h.entry t ht y hy)
    (Z_relative h.hM hδ N) (mul_nonneg (zero_le_one.trans (D_one _)) hz.le)
  exact contradiction_at h.hK hz hp hd (h.inequality t ht y hy) h₁ h₂

end Curvature.Parabolic.Continuation.Barrier
