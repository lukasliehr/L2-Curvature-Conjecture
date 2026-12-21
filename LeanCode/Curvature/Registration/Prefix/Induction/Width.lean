import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Width and finite propagation for a higher-order estimate

Lemma 130.18 (`st:fd195-2:induction`), final step. The two absorptions
are separate. The first is on each patch, the second is between
finite endpoint values on the same prefix. Neither requires subtracting
a supremum or dividing by a curvature size.
-/

open Filter Set
open scoped Real
noncomputable section

namespace Curvature.Registration.Prefix.Induction

def width (prev A L η : ℝ) :=
  min prev (min (((2*A)^2)⁻¹) (((2*L^2*η)^2)⁻¹))

variable {prev A L η ℓ : ℝ}

theorem width_pos (hp : 0 < prev) (ha : 1 ≤ A) (hl : 1 ≤ L) (hη : 0 < η) :
    0 < width prev A L η := by
  have ha' := zero_lt_one.trans_le ha
  have hl' := zero_lt_one.trans_le hl
  unfold width
  positivity

theorem width_mono (prev A L η : ℝ) : width prev A L η ≤ prev := min_le_left _ _

private theorem sqrt_bound {x : ℝ} (hx : 0 < x) (h : ℓ ≤ ((2*x)^2)⁻¹) :
    √ℓ * x ≤ 1/2 := by
  have hh : √ℓ ≤ (2*x)⁻¹ :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by rw [inv_pow]; exact h⟩
  have hh' := (le_inv_mul_iff₀ (by positivity : 0 < 2*x)).mp
    (show √ℓ ≤ (2*x)⁻¹ * 1 from by simpa using hh)
  linarith

theorem width_bounds (ha : 1 ≤ A) (hl : 1 ≤ L) (hη : 0 < η)
    (h : ℓ ≤ width prev A L η) :
    ℓ ≤ prev ∧ √ℓ * A ≤ 1/2 ∧ √ℓ * (L^2*η) ≤ 1/2 := by
  obtain ⟨hp,h₁,h₂⟩ := (show ℓ ≤ prev ∧ ℓ ≤ ((2*A)^2)⁻¹ ∧ ℓ ≤ ((2*L^2*η)^2)⁻¹ by
    simpa only [width,le_min_iff] using h)
  rw [mul_assoc] at h₂
  exact ⟨hp,sqrt_bound (zero_lt_one.trans_le ha) h₁,sqrt_bound (by positivity) h₂⟩

theorem absorb_member {Y I Q : ℝ} (hy : 0 ≤ Y) (hs : √ℓ*A ≤ 1/2)
    (he : Y ≤ A * (I + √ℓ*(Y + Q))) :
    Y ≤ 2*A * (I + √ℓ*Q) := by
  linarith only [he,mul_le_mul_of_nonneg_right hs hy]

theorem endpoint {Q a b a₀ Z : ℝ}
    (hQ : 0 ≤ Q) (hb : 0 ≤ b) (ha₀ : 0 ≤ a₀)
    (hle : a₀ ≤ a) (hs : a₀ ≤ η) (hη : η ≤ 1)
    (hℓ : ℓ ≤ 1) (hl : 1 ≤ L) (hw : √ℓ * (L^2*η) ≤ 1/2)
    (hz : Z ≤ L * (Q + a + √ℓ * a₀ * (b + η))) (ht : b ≤ L * Z) :
    b ≤ (4*L^2) * (Q+a) := by
  have hl' := zero_le_one.trans hl
  have h₁ := ht.trans (mul_le_mul_of_nonneg_left hz hl')
  have h₂ : L^2 * √ℓ * a₀ * b ≤ b/2 := by
    have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ L^2 * √ℓ by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh hb,mul_le_mul_of_nonneg_right hw hb]
  have h₃ : √ℓ * a₀ * η ≤ a :=
    (mul_le_of_le_one_right (by positivity) hη).trans
      ((mul_le_of_le_one_left ha₀ (Real.sqrt_le_one.mpr hℓ)).trans hle)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg L),mul_nonneg (sq_nonneg L) hQ]

def iterate (U B : ℝ) (k : ℕ) := (2*U)^k * B

def propagated (T d U B : ℝ) := iterate U B ⌈T/d⌉₊

theorem iterate_ge {U B : ℝ} (hU : 1 ≤ U) (hB : 1 ≤ B) (k : ℕ) :
    1 ≤ iterate U B k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hB

theorem propagate {T d U B Q : ℝ} (hd : 0 < d) (hu : 1 ≤ U) (hb : 1 ≤ B)
    (hq : 0 ≤ Q) {J : Set ℝ} (hj : J.OrdConnected) (h₀ : 0 ∈ J)
    (hn : ∀ s ∈ J, 0 ≤ s) (hT : ∀ s ∈ J, s ≤ T) (H : J → ℝ)
    (hi : H ⟨0,h₀⟩ ≤ B*Q)
    (hstep : ∀ a s : J, a < s → s.val - a.val ≤ d → H s ≤ U*(Q + H a)) :
    ∀ s : J, H s ≤ propagated T d U B * Q := by
  have hu' := zero_le_one.trans hu
  have grow (k : ℕ) : iterate U B (k+1) = 2*U * iterate U B k := by
    rw [iterate,iterate,pow_succ]
    ring
  have bound (k : ℕ) (s : J) (hs : s.val ≤ k*d) : H s ≤ iterate U B k * Q := by
    induction k generalizing s with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at hs
      have he : s = ⟨0,h₀⟩ := Subtype.ext (le_antisymm hs (hn _ s.property))
      simpa only [he,iterate,pow_zero,one_mul] using hi
    | succ k ih =>
      rw [grow]
      have hq' := le_mul_of_one_le_left hq (iterate_ge hu hb k)
      by_cases h : s.val ≤ k*d
      · exact (ih s h).trans (by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (hq.trans hq') (by linarith))
      · let a : J := ⟨k*d,hj.out h₀ s.property ⟨by positivity,(lt_of_not_ge h).le⟩⟩
        rw [Nat.cast_succ,add_mul,one_mul] at hs
        have h₁ : s.val-a.val ≤ d := sub_le_iff_le_add'.mpr hs
        refine (hstep a s (lt_of_not_ge h) h₁).trans ?_
        linarith only [mul_le_mul_of_nonneg_left (add_le_add hq' (ih a le_rfl)) hu']
  intro s
  exact bound _ s ((hT s.val s.property).trans ((div_le_iff₀ hd).mp (Nat.le_ceil (T/d))))

end Curvature.Registration.Prefix.Induction
