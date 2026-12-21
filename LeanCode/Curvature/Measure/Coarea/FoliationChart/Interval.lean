import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Order.IntermediateValue

/-!
# Connected intervals and positive derivatives across cuts

`st:xb-208:interval-order`. The real functions are total representatives
with continuity only on the indicated interval. The derivative condition
is imposed on each open piece, so there is no derivative at a junction
to choose. The subdivision can have repeated cuts.
-/

open Set

namespace Curvature.Coarea

theorem interval_inter {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected) :
    (I ∩ J).OrdConnected := hI.inter hJ

theorem interval_connected {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nonempty) :
    IsConnected I := ⟨hne,hI.isPreconnected⟩

theorem interval_values {I : Set ℝ} {f : ℝ → ℝ} (hI : I.OrdConnected) (hf : ContinuousOn f I) :
    (f '' I).OrdConnected ∧
    ∀ a ∈ I, ∀ b ∈ I, a ≤ b → uIcc (f a) (f b) ⊆ f '' Icc a b := by
  refine ⟨isPreconnected_iff_ordConnected.mp (hI.isPreconnected.image f hf),
    fun a ha b hb hab => ?_⟩
  have hc : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hf.mono (hI.out ha hb)
  simpa only [uIcc_of_le hab] using intermediate_value_uIcc hc

theorem strictMonoOn_pieces {t : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ}
    (ht : ∀ i < n, t i ≤ t (i+1)) (hf : ContinuousOn f (Icc (t 0) (t n)))
    (hd : ∀ i < n, ∀ x ∈ Ioo (t i) (t (i+1)), 0 < deriv f x) :
    StrictMonoOn f (Icc (t 0) (t n)) := by
  have hb (j : ℕ) (hj : j ≤ n) : t 0 ≤ t j := by
    induction j with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (ht i hj)
  induction n with
  | zero =>
    intro x hx y hy hxy
    exact (hxy.not_ge (hy.2.trans hx.1)).elim
  | succ n ih =>
    have h₀ := hb n (by omega)
    have h₁ := ht n (by omega)
    have hl := ih (fun i hi => ht i (by omega)) (hf.mono (Icc_subset_Icc_right h₁))
      (fun i hi => hd i (by omega)) (fun j hj => hb j (by omega))
    have hr : StrictMonoOn f (Icc (t n) (t (n+1))) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf.mono (Icc_subset_Icc_left h₀))
      rw [interior_Icc]
      exact hd n (by omega)
    rw [← Icc_union_Icc_eq_Icc h₀ h₁]
    exact hl.union hr (isGreatest_Icc h₀) (isLeast_Icc h₁)

end Curvature.Coarea
