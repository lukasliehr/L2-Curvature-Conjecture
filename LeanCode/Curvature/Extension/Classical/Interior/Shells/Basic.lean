import Curvature.Extension.Classical.Annuli

/-!
# Nested compact shells

Part 8, Lemma 42.11. The interpolation enlarges the shell by the same
positive amount on both sides, chosen before the interpolation parameters.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

structure Shell where
  inner : ℝ
  outer : ℝ
  left : 5/12 < inner
  width : inner < outer
  right : outer < 6

namespace Shell

variable (H : Shell) {s t : ℝ}

def carrier : Set X := {x | H.inner ≤ ‖x‖ ∧ ‖x‖ ≤ H.outer}

theorem compact : IsCompact H.carrier :=
  (isCompact_closedBall (0 : X) H.outer).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun _ hx ↦ by simpa [mem_closedBall] using hx.2

theorem subset : H.carrier ⊆ (shellD : Set X) :=
  fun _ hx ↦ ⟨H.left.trans_le hx.1, hx.2.trans_lt H.right⟩

def core : Shell := ⟨11/24, 5, by norm_num, by norm_num, by norm_num⟩

theorem core_contains : shellA ⊆ interior core.carrier := by
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset ((isOpen_Ioo.preimage continuous_norm).mem_nhds
    (show x ∈ (fun v : X ↦ ‖v‖) ⁻¹' Ioo core.inner core.outer from
      ⟨lt_of_lt_of_le (by norm_num [core] : core.inner < 1 / 2) hx.1,
        lt_of_le_of_lt hx.2 (by norm_num [core])⟩))
  exact fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩

def gap : ℝ := min (H.inner - 5/12) (6 - H.outer) / 2

theorem gap_pos : 0 < H.gap :=
  half_pos (lt_min (sub_pos.mpr H.left) (sub_pos.mpr H.right))

def larger : Shell where
  inner := H.inner - H.gap
  outer := H.outer + H.gap
  left := by
    unfold gap
    linarith [H.left, min_le_left (H.inner - 5/12) (6-H.outer)]
  width := by linarith [H.width, H.gap_pos]
  right := by
    unfold gap
    linarith [H.right, min_le_right (H.inner - 5/12) (6-H.outer)]

def stage (t : ℝ) : Set X :=
  {x | H.inner - t*H.gap ≤ ‖x‖ ∧ ‖x‖ ≤ H.outer + t*H.gap}

theorem stage_zero : H.stage 0 = H.carrier := by simp [stage, carrier]

theorem stage_one : H.stage 1 = H.larger.carrier := by simp [stage, carrier, larger]

theorem stage_mono (h : t ≤ s) : H.stage t ⊆ H.stage s := by
  have he := mul_le_mul_of_nonneg_right h H.gap_pos.le
  exact fun _ hx ↦ ⟨(sub_le_sub_left he _).trans hx.1, hx.2.trans (add_le_add_right he _)⟩

theorem stage_subset (ht : t ∈ Icc (0:ℝ) 1) : H.stage t ⊆ H.larger.carrier :=
  H.stage_one ▸ H.stage_mono ht.2

theorem stage_compact (ht : t ∈ Icc (0:ℝ) 1) : IsCompact (H.stage t) :=
  H.larger.compact.of_isClosed_subset (isClosed_Icc.preimage continuous_norm) (H.stage_subset ht)

end Shell
end Curvature.Extension.Classical.Interior
