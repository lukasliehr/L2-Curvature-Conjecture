import Curvature.Registration.InverseAgreement
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuation inside an open ball with varying radius

For `st:fd034-2:ball-flow`, a first exit would minimize the parameter
on a compact set. Before the exit the speed bound applies. The segment
estimate at the exit itself uses derivatives only on the preceding
half-open interval. A strict radius margin rules out that first exit.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Registration

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem ball_continuation {x v : ℝ → V} {ρ : ℝ → ℝ} {L : ℝ}
    (hr : ContinuousOn ρ (Icc 0 1))
    (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt x (v s) (Icc 0 1) s)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, (∀ t ∈ Icc 0 s, ‖x t‖ < ρ t) → ‖v s‖ ≤ L)
    (hm : ∀ s ∈ Icc (0:ℝ) 1, ‖x 0‖ + L*s < ρ s) :
    (∀ s ∈ Icc (0:ℝ) 1, ‖x s‖ < ρ s) ∧ ‖x 1 - x 0‖ ≤ L := by
  let B := {s : ℝ | s ∈ Icc (0:ℝ) 1 ∧ ρ s ≤ ‖x s‖}
  have hc : ContinuousOn x (Icc (0:ℝ) 1) := fun s hs => (hd s hs).continuousWithinAt
  have hk : IsCompact B :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hr hc.norm) (fun _ h => h.1)
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (h : ∀ s ∈ Ico 0 r, ‖x s‖ < ρ s) :
      ‖x r - x 0‖ ≤ L*r := by
    have hu : Icc (0:ℝ) r ⊆ Icc 0 1 := Icc_subset_Icc_right hr.2
    conv_rhs => rw [← sub_zero r]
    exact norm_image_sub_le_of_norm_deriv_le_segment' (f' := v)
      (fun s hs => (hd s (hu hs)).mono hu)
      (fun s hs => hb s (hu (Ico_subset_Icc_self hs)) (fun t ht =>
        h t ⟨ht.1,ht.2.trans_lt hs.2⟩)) r (right_mem_Icc.mpr hr.1)
  have H (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖x s‖ < ρ s := by
    by_contra! h
    obtain ⟨r,⟨hr,hh⟩,hd⟩ := hk.exists_isMinOn ⟨s,hs,h⟩ continuousOn_id
    have hu : ∀ t ∈ Ico 0 r, ‖x t‖ < ρ t := by
      intro t ht
      by_contra! ht'
      exact ht.2.not_ge (hd (show t ∈ B from ⟨⟨ht.1,ht.2.le.trans hr.2⟩,ht'⟩))
    exact (hm r hr).not_ge (hh.trans ((norm_le_norm_sub_add (x r) (x 0)).trans
      (by rw [add_comm]; exact add_le_add le_rfl (he r hr hu))))
  refine ⟨H,?_⟩
  simpa only [mul_one] using he 1 (right_mem_Icc.mpr zero_le_one)
    (fun s hs => H s (Ico_subset_Icc_self hs))

end Curvature.Registration
