import Curvature.Optical.Massive.Sobolev.Orders
import Curvature.Heat.Scale.Operators.Dilation

/-!
# Endpoint transfers and the quadratic interpolation constant

A bounded pivot map need only lift each order-one input to a
compatible output with the same bound. The real list interpolation
formula supplies both conversion factors in the interior.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Sums

open Curvature.Interpolation (Pair inclusion c c_pos)
open Sharp.Interpolation (realPair real_size)
open Sharp.Euclidean (realSize)
open Sobolev (L2Class Hs)

variable {E Y V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (i : V →L[ℝ] E) (j : W →L[ℝ] Y)
    (hi : Function.Injective i) (hj : Function.Injective j) {B s : ℝ}

open scoped Classical in
def first (i : V →L[ℝ] E) (x : E) :=
  if h : x ∈ Set.range i then ‖h.choose‖ₑ else ⊤

include hi in
theorem first_image (f : V) : first i (i f) = ‖f‖ₑ := by
  have hh : i f ∈ Set.range i := ⟨f,rfl⟩
  rw [first,dif_pos hh,hi hh.choose_spec]

theorem first_finite (x : E) : first i x < ⊤ ↔ x ∈ Set.range i := by
  by_cases hx : x ∈ Set.range i
  · rw [first,dif_pos hx]
    exact iff_of_true enorm_lt_top hx
  · rw [first,dif_neg hx]
    simp [hx]

open scoped Classical in
def level (i : V →L[ℝ] E) (hi : Function.Injective i) (s : ℝ) (x : E) :=
  if s = 0 then ‖x‖ₑ else if s = 1 then first i x else (inclusion i.toLinearMap hi).size s x

theorem transfer (U : E →L[ℝ] Y) (hB : 0 ≤ B)
    (h₀ : ∀ x, ‖U x‖ ≤ B * ‖x‖)
    (h₁ : ∀ v, ∃ w, j w = U (i v) ∧ ‖w‖ ≤ B * ‖v‖) (x : E) (s : ℝ) :
    (inclusion j.toLinearMap hj).size s (U x) ≤ ENNReal.ofReal B *
      (inclusion i.toLinearMap hi).size s x := by
  have h : Pair.Transfers (inclusion i.toLinearMap hi) (inclusion j.toLinearMap hj)
      B B x (U x) := by
    intro y v he
    change y + i v = x at he
    obtain ⟨w,hw,hb⟩ := h₁ v
    refine ⟨U y,w,?_,h₀ y,hb⟩
    change U y + j w = U x
    rw [hw,← map_add,he]
  simpa only [max_self] using h.size_max (Pair.mem_inclusion _ x) hB s

include hi hj in
theorem transfer_first (U : E →L[ℝ] Y) (hB : 0 < B)
    (h₁ : ∀ v, ∃ w, j w = U (i v) ∧ ‖w‖ ≤ B * ‖v‖) (x : E) :
    first j (U x) ≤ ENNReal.ofReal B * first i x := by
  by_cases hx : x ∈ Set.range i
  · obtain ⟨v,rfl⟩ := hx
    obtain ⟨w,hw,hb⟩ := h₁ v
    rw [← hw,first_image _ hj,first_image _ hi,← ofReal_norm,← ofReal_norm,
      ← ENNReal.ofReal_mul hB.le]
    exact ENNReal.ofReal_le_ofReal hb
  · rw [show first i x = ⊤ from dif_neg hx,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hB).ne']
    exact le_top

theorem transfer_level (U : E →L[ℝ] Y) (hB : 0 < B)
    (h₀ : ∀ x, ‖U x‖ ≤ B * ‖x‖)
    (h₁ : ∀ v, ∃ w, j w = U (i v) ∧ ‖w‖ ≤ B * ‖v‖) (x : E) (s : ℝ) :
    level j hj s (U x) ≤ ENNReal.ofReal B * level i hi s x := by
  unfold level
  split
  · rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hB.le]
    exact ENNReal.ofReal_le_ofReal (h₀ x)
  split
  · exact transfer_first i j hi hj U hB h₁ x
  exact transfer i j hi hj U hB.le h₀ h₁ x s

end Curvature.Optical.Massive.Sums
