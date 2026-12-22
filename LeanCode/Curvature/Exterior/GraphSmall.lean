import Curvature.Exterior.Buffered

/-!
# Smallness and height on the buffered graph

In `st:fd094-1:graph-domain` a single threshold bounds the amplitude,
the metric error and the slope. The height term quadratic in the
initial size also gains the inverse dyadic radius from the time width.
-/

open Set
noncomputable section

namespace Curvature.Exterior.GraphSmall

def threshold (K H M₀ : ℝ) :=
  min 1 (min 1 graphThreshold / (8 * (K + M₀*K + H*(1+K))))

variable {K H M₀ η a p t : ℝ}

theorem threshold_pos (hK : 1 ≤ K) (hH : 0 < H) (h₀ : 0 < M₀) :
    0 < threshold K H M₀ :=
  lt_min zero_lt_one (div_pos (lt_min zero_lt_one graphThreshold_pos) (by positivity))

theorem threshold_le_one (K H M₀ : ℝ) : threshold K H M₀ ≤ 1 :=
  min_le_left _ _

theorem bounds (hK : 1 ≤ K) (hH : 0 < H) (h₀ : 0 < M₀)
    (hη : 0 ≤ η) (hsmall : η ≤ threshold K H M₀)
    (ha : 0 ≤ a) (hA : a ≤ K*η) (hp : 0 ≤ p) (hP : p ≤ H*(η+a)) :
    a ≤ 1 ∧ M₀*a ≤ 1/8 ∧ p ≤ 1/4 ∧ p^2 + 2*M₀*a ≤ min 1 graphThreshold / 2 := by
  let D := K + M₀*K + H*(1+K)
  let γ := min 1 graphThreshold
  have hD : 0 < D := by unfold D; positivity
  have hγ : γ ≤ 1 := min_le_left _ _
  have h : η * (8*D) ≤ γ :=
    (le_div_iff₀ (by positivity : 0 < 8*D)).mp (hsmall.trans (min_le_right _ _))
  have small {c : ℝ} (hc : c ≤ D) : c*η ≤ γ/8 :=
    (mul_le_mul_of_nonneg_right hc hη).trans (by linarith only [h])
  have h₁ : a ≤ γ/8 := hA.trans (small (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (by positivity)) (by positivity)))
  have h₂ : M₀*a ≤ γ/8 := by
    refine (mul_le_mul_of_nonneg_left hA h₀.le).trans ?_
    rw [← mul_assoc]
    exact small (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity))
  have h₃ : p ≤ γ/8 := by
    refine hP.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hA) hH.le).trans ?_)
    rw [← one_add_mul, ← mul_assoc]
    exact small (le_add_of_nonneg_left (by positivity))
  have hs : p ≤ 1/4 := by linarith only [h₃,hγ]
  have hs' : p^2 ≤ p := by
    rw [sq]
    exact mul_le_of_le_one_left hp (hs.trans (by norm_num))
  refine ⟨by linarith only [h₁,hγ], by linarith only [h₂,hγ], hs, ?_⟩
  change p^2 + 2*M₀*a ≤ γ / 2
  linarith only [hs',h₂,h₃,ha.trans h₁]

theorem height {f : Fields} {j : ℕ} (ht : t ∈ Icc 0 (width f j))
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hS : f.S ≤ 1) (hw : width f j ≤ 2) :
    (a + η^2)*t ≤ 16*(a + η^2 / radius j) := by
  have h := (le_div_iff₀ (scale_pos (radius_pos j))).mp ht.2
  rw [lengthScale] at h
  have hR : t ≤ 16 / radius j :=
    (le_div_iff₀ (radius_pos j)).mpr (by linarith only [h,hS])
  calc
    _ ≤ a*16 + η^2*(16 / radius j) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (ht.2.trans (hw.trans (by norm_num))) ha)
        (mul_le_mul_of_nonneg_left hR (pow_nonneg hη _))
    _ = _ := by ring

end Curvature.Exterior.GraphSmall
