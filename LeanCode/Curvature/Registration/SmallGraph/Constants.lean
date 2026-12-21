import Curvature.Registration.Graph

/-!
# Uniform choices for the graph continuation

Lemma 1.23. The time bound is selected before the physical slab or the
model is given. The accelerated normal, the graph height and the
spatial slope each have a strict margin at the chosen time.

See `st:fe001-1:graphs`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Sobolev (axis)
open Einstein (X)
open Chart (Form)

variable {a ε A B T t : ℝ}

def rate (A B : ℝ) := 3*A + 48*B

def delta (a ε A B : ℝ) := min 1 (min a ε) / (200 * rate A B)

theorem rate_lower (hA : 0 ≤ A) (hB : 1 ≤ B) : 48 ≤ rate A B := by
  unfold rate
  linarith

theorem delta_pos (ha : 0 < a) (he : 0 < ε) (hA : 0 ≤ A) (hB : 1 ≤ B) :
    0 < delta a ε A B :=
  div_pos (lt_min zero_lt_one (lt_min ha he))
    (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (rate_lower hA hB)))

theorem delta_estimates (ha : 0 < a) (he : 0 < ε) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (ht : 0 ≤ T) (hT : T ≤ delta a ε A B) :
    3 < radius 4 5 T 0 ∧ 2*T < a/2 ∧ 2*T < ε ∧ rate A B*T ≤ 1/200 ∧
      2*(8*rate A B+2*B)*T ≤ 20*rate A B*T ∧ 20*rate A B*T < ε ∧ 1+4*T < 2 := by
  have hr := rate_lower hA hB
  have hh := (le_div_iff₀ (by linarith : 0 < 200 * rate A B)).mp hT
  rw [le_min_iff,le_min_iff] at hh
  have h₁ := mul_le_mul_of_nonneg_right hr ht
  have h₂ : B*T ≤ rate A B*T :=
    mul_le_mul_of_nonneg_right (by unfold rate; linarith) ht
  unfold radius
  rcases hh with ⟨hl,hu,hv⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem delta_radius (ha : 0 < a) (he : 0 < ε) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (ht : 0 < T) (hT : T ≤ delta a ε A B) (hs : t ∈ Icc 0 T) :
    3 < radius 4 5 T t ∧ radius 4 5 T t ≤ 4 := by
  have hh := (delta_estimates ha he hA hB ht.le hT).1
  unfold radius at *
  constructor <;> linarith [hs.1,hs.2]

theorem strict_bounds (ha : 0 < a) (he : 0 < ε) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (ht : 0 < T) (hT : T ≤ delta a ε A B) (hs : t ∈ Icc 0 T)
    {r y d : ℝ} (hr : r ≤ rate A B * (T-t)) (hy : y ≤ 2*(T-t)) (hd : d ≤ 2*(8*r+B*y)) :
    r < 1/100 ∧ y < a/2 ∧ y < ε ∧ d < ε := by
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅,_⟩ := delta_estimates ha he hA hB ht.le hT
  have hr' := mul_le_mul_of_nonneg_left (sub_le_self T hs.1)
    (show 0 ≤ rate A B by linarith [rate_lower hA hB])
  have hy' := mul_le_mul_of_nonneg_left (show y ≤ 2*T by linarith [hs.1]) (zero_le_one.trans hB)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [hs.1]

end Curvature.Registration.SmallGraph
