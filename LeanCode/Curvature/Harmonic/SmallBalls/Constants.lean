import Curvature.Harmonic.Buffered
import Curvature.Harmonic.PhysicalRadius

/-!
# Numerical choices for small rescaled balls

For `st:nonlinear:all-centers:small-balls`, the constants depend on the
physical bounds and the requested tolerance and ball radius. No choice
involves a manifold, tensor, centre or chart.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Harmonic.SmallBalls

open LimitNotation (ε₁ ε₁_pos)
open MetricChange (ballPower ballPower_nonneg)
open Buffered (G₀ F₀ K₀ D₀ Ch one_le_Ch)

variable {v δ L P ρ ε r : ℝ}

def tolerance (δ L : ℝ) : ℝ := min ε₁ (δ / (8 * (1 + ballPower L (1/2))))

theorem tolerance_mem (hδ : 0 < δ) (L : ℝ) : tolerance δ L ∈ Ioc (0:ℝ) ε₁ := by
  have := ballPower_nonneg L (1/2)
  exact ⟨lt_min ε₁_pos (by positivity), min_le_left _ _⟩

theorem tolerance_bounds (hδ : 0 < δ) (L : ℝ) :
    2 * tolerance δ L ≤ δ / 4 ∧ ballPower L (1/2) * (2 * tolerance δ L) ≤ δ / 4 := by
  have h := ballPower_nonneg L (1/2)
  have he := (tolerance_mem hδ L).1
  have hu : tolerance δ L ≤ δ / (8 * (1 + ballPower L (1/2))) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hu
  constructor <;> nlinarith

theorem G_nonneg (he : 0 < ε) (hρ : 0 < ρ) : 0 ≤ G₀ ε ρ := by
  have hc := zero_lt_one.trans_le one_le_Ch
  unfold G₀
  positivity

theorem D_nonneg (he : 0 < ε) (hρ : 0 < ρ) (hP : 0 ≤ P) : 0 ≤ D₀ ε ρ P := by
  have := G_nonneg he hρ
  unfold D₀ F₀ K₀
  positivity

def A₀ (ε ρ P L : ℝ) := max 1 (ballPower L (1/3)) * G₀ ε ρ + D₀ ε ρ P

def H₀ (P L : ℝ) := K₀ P * ballPower L (1/4)

theorem A_nonneg (he : 0 < ε) (hρ : 0 < ρ) (hP : 0 ≤ P) (L : ℝ) : 0 ≤ A₀ ε ρ P L :=
  add_nonneg (mul_nonneg (le_max_of_le_left zero_le_one) (G_nonneg he hρ)) (D_nonneg he hρ hP)

theorem H_nonneg (P L : ℝ) : 0 ≤ H₀ P L :=
  mul_nonneg (by unfold K₀; positivity) (ballPower_nonneg _ _)

def threshold (ρ δ L A H : ℝ) : ℝ :=
  min (ρ / (4 * L)) (min ((δ / (4 * (1 + A))) ^ 2) ((δ / (4 * (1 + H))) ^ 4))

theorem threshold_pos {A H : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hL : 0 < L)
    (hA : 0 ≤ A) (hH : 0 ≤ H) : 0 < threshold ρ δ L A H := by
  unfold threshold
  positivity

theorem threshold_bounds {A H : ℝ} (hδ : 0 < δ) (hL : 0 < L) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hr : 0 < r) (hu : r ≤ threshold ρ δ L A H) :
    r * L ≤ ρ / 4 ∧ √r * A ≤ δ / 4 ∧ r ^ (1/4:ℝ) * H ≤ δ / 4 := by
  obtain ⟨h₁, h₂, h₃⟩ := (le_min_iff.mp hu).imp_right le_min_iff.mp
  rw [le_div_iff₀ (by positivity)] at h₁
  have hs : √r ≤ δ / (4 * (1 + A)) := Real.sqrt_le_iff.mpr ⟨by positivity, h₂⟩
  have ht : r ^ (1/4:ℝ) ≤ δ / (4 * (1 + H)) := by
    refine (Real.rpow_le_rpow hr.le h₃ (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity), show ((4:ℕ):ℝ) * (1/4) = 1 by norm_num,
      Real.rpow_one]
  rw [le_div_iff₀ (by positivity)] at hs ht
  exact ⟨by linarith, by nlinarith [Real.sqrt_nonneg r],
    by nlinarith [Real.rpow_pos_of_pos hr (1/4)]⟩

def radius (P : ℝ) (hv : 0 < v) (hδ : 0 < δ) (L : ℝ) : ℝ :=
  let ρ := physicalRadius P hv (tolerance_mem hδ L)
  threshold ρ δ L (A₀ (tolerance δ L) ρ P L) (H₀ P L)

theorem radius_pos (hP : 0 ≤ P) (hv : 0 < v) (hδ : 0 < δ) (hL : 0 < L) :
    0 < radius P hv hδ L :=
  threshold_pos (physicalRadius_pos _ _ _) hδ hL
    (A_nonneg (tolerance_mem hδ L).1 (physicalRadius_pos _ _ _) hP _) (H_nonneg _ _)

end Curvature.Harmonic.SmallBalls
