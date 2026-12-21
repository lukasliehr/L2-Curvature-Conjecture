import Curvature.Registration.Family.Geometry.Constants
import Curvature.Geometry.Distance

/-!
# Constants and global metric step for the coarse distance estimate

For `st:global-maximal:coarse`, the local range is s = 2 c₂ r.
Induct on half-steps of length s/2. An approximate segment of
length s from the second endpoint reduces the number of half-steps,
and its error is absorbed by the second copy of the time increment.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Registration.FamilyConstants

variable (F : FamilyConstants)

def Rm := (F.R₁ + F.RU)/2
def c₂ := (F.Rm - F.R₁) / (4 * √F.Λ)
def C₂ := F.Λ + 2 * √F.Λ * F.C₀
def C₁ (c : ℝ) := F.C₂ * (1+c/F.c₂)
def step (r : ℝ) := 2 * F.c₂ * r

theorem Rm_bounds : F.R₁ < F.Rm ∧ F.Rm < F.RU := by
  unfold Rm
  constructor <;> linarith [F.middle]

theorem c₂_pos : 0 < F.c₂ :=
  div_pos (sub_pos.mpr F.Rm_bounds.1)
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr F.Λ_pos))

theorem step_pos {r : ℝ} (hr : 0 < r) : 0 < F.step r :=
  mul_pos (mul_pos (by norm_num) F.c₂_pos) hr

theorem twice_step (r : ℝ) :
    2 * F.step r = r / √F.Λ * (F.Rm - F.R₁) := by
  unfold step c₂
  ring

theorem C₂_ge : 1 ≤ F.C₂ := F.one_le.trans
  (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) F.C₀_pos.le))

theorem C₂_pos : 0 < F.C₂ := zero_lt_one.trans_le F.C₂_ge

variable {c r t : ℝ}

theorem C₁_ge (hc : 0 < c) : F.C₂ ≤ F.C₁ c :=
  le_mul_of_one_le_right F.C₂_pos.le
    (le_add_of_nonneg_right (div_nonneg hc.le F.c₂_pos.le))

theorem step_cost (ht : t ≤ c*r) :
    F.C₂ * (F.step r + 2*t) ≤ F.C₁ c * F.step r := by
  have he : F.C₁ c * F.step r = F.C₂ * (F.step r + 2*(c*r)) := by
    have h := F.c₂_pos
    unfold C₁ step
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (by linarith) F.C₂_pos.le

theorem chain {M N : Type*} [MetricSpace M] [MetricSpace N]
    (hs : HasApproximateSegments M) (f : M → N)
    (hr : 0 < r) (ht : 0 < t) (hc : 0 < c) (hb : t ≤ c*r)
    (local_bound : ∀ p q, dist p q ≤ F.step r → dist (f p) (f q) ≤ F.C₂ * (dist p q + t))
    (p q : M) : dist (f p) (f q) ≤ F.C₁ c * dist p q + F.C₂ * t := by
  have ha := F.step_pos hr
  have h₂ := F.C₂_pos
  have h₁ := h₂.trans_le (F.C₁_ge hc)
  let δ := min (F.step r/2) (F.C₂*t / F.C₁ c)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ' : F.C₁ c * δ ≤ F.C₂*t := by
    rw [mul_comm]
    exact (le_div_iff₀ h₁).mp (min_le_right _ _)
  have hδs : δ ≤ F.step r/2 := min_le_left _ _
  have small (y : M) (h : dist p y ≤ F.step r) :
      dist (f p) (f y) ≤ F.C₁ c * dist p y + F.C₂ * t := by
    have H := local_bound p y h
    rw [mul_add] at H
    exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_right (F.C₁_ge hc) dist_nonneg) _)
  obtain ⟨n,hn⟩ := exists_nat_gt (dist p q / (F.step r/2))
  have hd := ((div_lt_iff₀ (half_pos ha)).mp hn).le
  clear hn
  induction n generalizing q with
  | zero =>
    apply small
    rw [Nat.cast_zero,zero_mul] at hd
    exact hd.trans ha.le
  | succ n ih =>
    rcases le_or_gt (dist p q) (F.step r) with h|h
    · exact small _ h
    obtain ⟨w,hw,hw'⟩ := hs q p (F.step r) δ ha.le (by rw [dist_comm]; exact h.le) hδ
    rw [dist_comm q p,dist_comm w p] at hw'
    rw [Nat.cast_succ] at hd
    have hi := ih w (by linarith)
    have hl := local_bound q w hw
    rw [dist_comm (f q)] at hl
    have hpw := mul_le_mul_of_nonneg_left hw'.le h₁.le
    have hqw := mul_le_mul_of_nonneg_left hw h₂.le
    refine (dist_triangle (f p) (f w) (f q)).trans ?_
    linarith only [hi,hl,hpw,hqw,hδ',F.step_cost hb]

end Curvature.Registration.FamilyConstants
