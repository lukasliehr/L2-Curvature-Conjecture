import Curvature.Parabolic.Continuation.Decay.Coordinates
import Curvature.Parabolic.Continuation.Decay.Increment

/-!
# Rapid decay of all mixed derivatives

Lemma 21.15 (`st:zero-strip:jets`). A compact thickening inside the
parameter domain gives one increment radius for an entire compact
set, including the empty set. Multiplication by the squared weight
before dividing by the step avoids all divisions by values of a jet.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Continuation.Decay
open Graph (Plane)
open Weight (power bracket)
open Pointwise (Point strip)

private theorem compare {y z : Plane} {N : ℝ} (hN : 0 ≤ N) (h : ‖z-y‖ ≤ 1) :
    power N y ^ 2 ≤ 2 ^ (2*N) * power (2*N) z := by
  have hn : ‖y‖ ≤ 1 + ‖z‖ := (norm_le_norm_sub_add y z).trans (add_le_add
    (by rwa [norm_sub_rev]) le_rfl)
  have he : bracket y ≤ 2 * bracket z := by
    unfold bracket
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [sq_le_sq₀ (norm_nonneg y) (by positivity : 0 ≤ 1 + ‖z‖) |>.mpr hn,
      sq_nonneg (‖z‖ - 1)]
  have ha := Real.rpow_le_rpow (Weight.pos y).le he (by positivity : 0 ≤ 2*N)
  rw [Real.mul_rpow (by norm_num) (Weight.pos z).le] at ha
  unfold power
  rwa [← Real.rpow_two,← Real.rpow_mul (Weight.pos y).le,mul_comm N]

private theorem divide {u v w h A c D m : ℝ} (hw : 0 < w) (hc : 0 < c)
    (hh : h = c/w) (hu : w^2*u ≤ A) (hv : w^2*v ≤ A)
    (hi : h*m ≤ u + v + h^2*D) : w*m ≤ (2*A + c^2*D)/c := by
  have ht := mul_le_mul_of_nonneg_left hi (sq_nonneg w)
  rw [mul_add,mul_add,show w^2 * (h*m) = w*m*c by rw [hh]; field_simp,
    show w^2 * (h^2*D) = c^2*D by rw [hh]; field_simp] at ht
  exact (le_div_iff₀ hc).mpr (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} {P : Set E} {r : Point E → ℝ} {n : ℕ}

theorem step (hab : a < b) (ho : IsOpen P) (hs : ContDiffOn ℝ ∞ r (strip a b P))
    (hb : Bounded a b P r) (v : Fin n → Point E) (w : Point E)
    (hr : Rapid a b P (jet a b P r v)) :
    Rapid a b P (jet a b P r (Fin.cons w v)) := by
  intro K hk hK N hN
  obtain ⟨d,hd,hL⟩ := hk.exists_cthickening_subset_open ho hK
  let L := cthickening d K
  have hL' : IsCompact L := hk.cthickening
  obtain ⟨D,hD,h₂⟩ := hb L hL' hL (n+2) (Fin.cons w (Fin.cons w v))
  obtain ⟨C,hC,h₀⟩ := hr L hL' hL (2*N) (by positivity)
  let A := 2 ^ (2*N) * C
  let R := min d (min 1 ((b-a)/2))
  have hR : 0 < R := lt_min hd (lt_min zero_lt_one (half_pos (sub_pos.mpr hab)))
  let c := R / (1 + ‖w‖)
  have hc : 0 < c := div_pos hR (by positivity)
  have hc' : c * ‖w‖ ≤ R := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨(2*A+c^2*D)/c,by unfold A; positivity,?_⟩
  intro x hx
  have hw : 1 ≤ power N x.2.2 := Real.one_le_rpow (Weight.one_le _) hN
  have hm := mul_le_mul_of_nonneg_right (div_le_self hc.le hw) (norm_nonneg w)
  obtain ⟨δ,he,hn,hs'⟩ := segment w hx (div_pos hc (Weight.power_pos N x.2.2)) (hm.trans hc')
  have bound (z : Point E) (hz : z ∈ strip a b L) (hy : ‖z.2.2 - x.2.2‖ ≤ 1) :
      power N x.2.2 ^ 2 * ‖jet a b P r v z‖ ≤ A := by
    refine (mul_le_mul_of_nonneg_right (compare hN hy) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₀ z hz) (by positivity)
  refine divide (Weight.power_pos N _) hc he (bound (x + δ • w) ?_ hn) (bound x ?_ (by simp))
    (increment (unique hab ho) hs v hL hs' h₂)
  · simpa only [one_smul] using hs' (right_mem_Icc.mpr zero_le_one)
  · simpa only [zero_smul,add_zero] using hs' (left_mem_Icc.mpr zero_le_one)

theorem jets (hab : a < b) (ho : IsOpen P) (hs : ContDiffOn ℝ ∞ r (strip a b P))
    (hb : Bounded a b P r) (hr : Rapid a b P r) (n : ℕ) (v : Fin n → Point E) :
    Rapid a b P (fun z => iteratedFDerivWithin ℝ n r (strip a b P) z v) := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    have hh := step hab ho hs hb (Fin.tail v) (v 0) (ih (Fin.tail v))
    rw [Fin.cons_self_tail] at hh
    exact hh

theorem mixed (hab : a < b) (ho : IsOpen P) (hs : ContDiffOn ℝ ∞ r (strip a b P))
    (hb : Bounded a b P r) (hr : Rapid a b P r)
    {k : ℕ} (e : Fin k → Point E) (α : Sobolev.MultiIndex k) :
    Rapid a b P (Mixed.derivsWithin e α r (strip a b P)) :=
  jets hab ho hs hb hr _ ((Mixed.word α).map e).get

end Curvature.Parabolic.Continuation.Decay
