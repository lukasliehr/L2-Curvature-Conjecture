import Curvature.Exterior.Input
import Curvature.Exterior.Momentum.Increment

/-!
# Scales for the affine exterior phase

Step 1 of `st:a16-exterior:phase`. The time and radius comparisons
use only the low constant and the given coefficient thresholds. The
scaled annulus lies in the same dyadic buffer as the original data.
-/

open Set
open scoped Real
noncomputable section

namespace Curvature.Exterior.PhaseScales

open Angular (Space)

def D (B : ℕ → ℝ) (ℓ : ℕ) := max 1 (2 * 3^ℓ * B ℓ)

theorem one_le_D (B : ℕ → ℝ) (ℓ : ℕ) : 1 ≤ D B ℓ := le_max_left _ _

theorem le_D (B : ℕ → ℝ) (ℓ : ℕ) : 2 * 3^ℓ * B ℓ ≤ D B ℓ := le_max_right _ _

theorem D_congr {B B' : ℕ → ℝ} {ℓ : ℕ} (h : B ℓ = B' ℓ) : D B ℓ = D B' ℓ := by
  rw [D,D,h]

def threshold (ηb K L : ℝ) := min ηb (8*L*(1+4*L)*(K+1))⁻¹

variable {ηb K L Rb R₀ Λ η s : ℝ} {p : Parameters} {f : Fields} {j₀ j : ℕ}

theorem threshold_mem (hb : 0 < ηb) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    threshold ηb K L ∈ Ioc (0:ℝ) ηb :=
  ⟨lt_min hb (by positivity), min_le_left _ _⟩

theorem choose (Rb R₀ Λ : ℝ) :
    ∃ j₀, max (2*Rb) (max (2*R₀) (16*√Λ)) < radius j₀ :=
  pow_unbounded_of_one_lt _ (by norm_num : (1:ℝ) < 2)

theorem one_le_radius (j : ℕ) : 1 ≤ radius j :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem radius_bounds (hcut : max (2*Rb) (max (2*R₀) (16*√Λ)) < radius j₀)
    (hj : radius j₀ ≤ radius j) :
    Rb ≤ radius j ∧ R₀ < radius j / 2 ∧ √Λ / radius j < 1/16 := by
  obtain ⟨hb,hr⟩ := max_lt_iff.mp (hcut.trans_le hj)
  obtain ⟨h₀,hΛ⟩ := max_lt_iff.mp hr
  rw [div_lt_iff₀ (radius_pos j)]
  exact ⟨by linarith only [hb,radius_pos j], by linarith only [h₀], by linarith only [hΛ]⟩

/-- Convert between the comparison chart amplitude and the original
enlarged sequence at the exact same dyadic index. -/
theorem enlarged_eq (f : Fields) (η : ℝ) (j : ℕ) :
    f.enlarged η j = (radius j)^(-(1/2:ℝ)) * enlargedEnvelope η f.e j := by
  let r := (radius j)^(-(1/2:ℝ))
  have hr : r * r = (radius j)⁻¹ := by
    unfold r
    rw [← Real.rpow_add (radius_pos j), show -(1/2:ℝ) + -(1/2:ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  change r * f.e j + η^2 / radius j = r * (f.e j + η^2 * r)
  rw [mul_add,mul_left_comm r (η^2),hr,div_eq_mul_inv]

theorem lapse_le (d : Input p η f) (j : ℕ) : η^2 / radius j ≤ f.enlarged η j :=
  le_add_of_nonneg_left (d.amplitude_nonneg j)

theorem enlarged_nonneg (d : Input p η f) (j : ℕ) : 0 ≤ f.enlarged η j :=
  (div_nonneg (sq_nonneg _) (radius_pos j).le).trans (lapse_le d j)

theorem enlarged_le (d : Input p η f) (j : ℕ) : f.enlarged η j ≤ (p.K+1)*η := by
  rw [Fields.enlarged,add_mul,one_mul]
  refine add_le_add (d.amplitude_le j) ((div_le_self (sq_nonneg η) (one_le_radius j)).trans ?_)
  rw [sq]
  exact mul_le_of_le_one_left d.small.1 d.small.2

theorem small (d : Input p η f) (hL : 1 ≤ L) (hη : η ≤ threshold ηb p.K L) (j : ℕ) :
    f.enlarged η j ∈ Icc (0:ℝ) 1 ∧ L*(1+4*L)*f.enlarged η j ≤ 1/8 ∧
      L*f.enlarged η j ≤ 1/4 := by
  have hK := p.size
  have h : η * (8*L*(1+4*L)*(p.K+1)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity : 0 < 8*L*(1+4*L)*(p.K+1)),one_div]
    exact hη.trans (min_le_right _ _)
  have hs : L*(1+4*L)*f.enlarged η j ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (enlarged_le d j) (by positivity)).trans (by linarith only [h])
  have hε := enlarged_nonneg d j
  have hl := Momentum.small_force hL hε hs
  exact ⟨⟨hε,(le_mul_of_one_le_left hε hL).trans (hl.trans (by norm_num))⟩,
    hs,hl.trans (by norm_num)⟩

theorem mem_buffer (j : ℕ) {Y : Space} (hY : Y ∈ ScaledPhase.D) :
    radius j • Y ∈ buffer (radius j) 3 := by
  have hr := radius_pos j
  rw [buffer,mem_setOf_eq,norm_smul,Real.norm_of_nonneg hr.le]
  norm_num
  exact ⟨by linarith only [mul_lt_mul_of_pos_left hY.1 hr],
    by linarith only [mul_lt_mul_of_pos_left hY.2 hr]⟩

theorem physical {S : ℝ} {d : ScaledPhase Λ (radius j) R₀ S} {Y : Space}
    (hs : s ∈ d.J) (hY : Y ∈ ScaledPhase.D) :
    radius j * s ∈ Icc 0 S ∧ radius j • Y ∈ buffer (radius j) 3 :=
  ⟨d.scaled_time hs,mem_buffer j hY⟩

/-- Even the two boundary spheres of the terminal annulus scale
strictly inside the open set of terminal positions. -/
theorem terminal (j : ℕ) {x : Space} (hlo : 7*radius j/8 ≤ ‖x‖) (hhi : ‖x‖ ≤ 9*radius j/4) :
    (radius j)⁻¹ • x ∈ ScaledPhase.B := by
  have hr := radius_pos j
  rw [ScaledPhase.B,mem_setOf_eq,norm_smul,Real.norm_of_nonneg (by positivity),
    lt_inv_mul_iff₀ hr,inv_mul_lt_iff₀ hr]
  constructor <;> linarith

end Curvature.Exterior.PhaseScales
