import Curvature.Wave.Centered

/-!
# Reflection with a nonzero forcing term

For `st:fd029-3:linear-step`, a backward solution on the positive
parameter interval gives a forward solution on the first half of the
translated interval. Reverse the sign of the force together with the
time derivative. Both equations are valid at their closed endpoints.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave.Centered

variable {d q : ℕ} {S : System d q} {T lam Λ s : ℝ}
    {u v F G : Point d → Eucl q}

theorem reflected_time (hs : s ∈ Icc 0 T) : T - s ∈ Icc 0 T :=
  ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩

theorem shift_time (hs : s ∈ Icc 0 (2*T)) : s - T ∈ Icc (-T) T :=
  ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem translate_time (hs : s ∈ Icc (-T) T) : s + T ∈ Icc 0 (2*T) :=
  ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem reflect_solves_force (hT : 0 < T) (hv : ContDiffOn ℝ ∞ v (slab T))
    (he : S.backward.Solves T (slab T) v G) :
    (S.shift T).Solves T (slab T) (reflect T v) (fun p => -G (T-p.1,p.2)) := by
  rintro ⟨s,x⟩ hs
  have H := he (T-s,x) (reflected_time hs)
  simp only [System.backward,neg_sub,neg_apply,Finset.sum_neg_distrib] at H
  rw [reflect_dt hT hv hs]
  change S.A₀ (s-T,x) (-dt T v (T-s,x)) +
      (∑ j, S.A j (s-T,x) (dx v j (T-s,x))) + S.B (s-T,x) (v (T-s,x)) = -G (T-s,x)
  rw [map_neg,← H]
  abel

theorem restrict_solves_force (hT : 0 < T) (hu : ContDiffOn ℝ ∞ u (slab (2*T)))
    (he : S.Solves (2*T) (slab (2*T)) u F) :
    S.Solves T (slab T) u F := by
  have hi : Icc 0 T ⊆ Icc 0 (2*T) := Icc_subset_Icc_right (by linarith)
  intro p hp
  have hd := (Regular.of_smooth (by positivity) hu).time p (hi hp)
  have ht : dt T u p = dt (2*T) u p := (hd.mono hi).derivWithin (uniqueDiffOn_Icc hT _ hp)
  rw [ht]
  exact he p (hi hp)

/-- Compare the backward and extended solutions using their common
forcing and equal Cauchy values at the translated left endpoint. -/
theorem middle_force (h : (S.shift T).Bounded T lam Λ)
    (hu : ContDiffOn ℝ ∞ u (slab (2*T))) (he : (S.shift T).Solves (2*T) (slab (2*T)) u F)
    (hf : ContinuousOn F (slab (2*T)))
    (hv : ContDiffOn ℝ ∞ v (slab T)) (hw : S.backward.Solves T (slab T) v G)
    (hg : ∀ t ∈ Icc 0 T, ∀ x, F (t,x) = -G (T-t,x))
    (hi : ∀ x, u (0,x) = v (T,x)) (x : Eucl d) : u (T,x) = v (0,x) := by
  have hs : slab (d := d) T ⊆ slab (2*T) := fun _ hp =>
    Icc_subset_Icc_right (by linarith [h.time] : T ≤ 2*T) hp
  have hr : (S.shift T).Solves T (slab T) (reflect T v) F := by
    rintro ⟨t,y⟩ ht
    rw [hg _ ht]
    exact reflect_solves_force h.time hv hw _ ht
  have H := h.unique_c1 (hf.mono hs)
    ((hu.mono hs).of_le (by simp)) (restrict_solves_force h.time hu he)
    ((reflect_smooth hv).of_le (by simp)) hr (fun y => by simpa [reflect] using hi y)
  simpa only [reflect,sub_self] using H
    (show (T,x) ∈ slab T from right_mem_Icc.mpr h.time.le)

def dtCentered (T : ℝ) (u : Point d → Eucl q) (p : Point d) :=
  derivWithin (fun r => u (r,p.2)) (Icc (-T) T) p.1

theorem translate_dt (hT : 0 < T) (hu : ContDiffOn ℝ ∞ u (slab (2*T)))
    (hs : s ∈ Icc (-T) T) (x : Eucl d) :
    dtCentered T (u ∘ translate T) (s,x) = dt (2*T) u (s+T,x) := by
  have hd := (Regular.of_smooth (by positivity) hu).time (s+T,x) (translate_time hs)
  have he : HasDerivWithinAt (fun r => r+T) 1 (Icc (-T) T) s :=
    ((hasDerivAt_id' s).add_const T).hasDerivWithinAt
  have hc := hd.scomp_of_eq s he (fun _ => translate_time) rfl
  rw [one_smul] at hc
  exact hc.derivWithin (uniqueDiffOn_Icc (by linarith) _ hs)

theorem translate_solves_force (hT : 0 < T) (hu : ContDiffOn ℝ ∞ u (slab (2*T)))
    (he : (S.shift T).Solves (2*T) (slab (2*T)) u F) (hs : s ∈ Icc (-T) T) (x : Eucl d) :
    S.A₀ (s,x) (dtCentered T (u ∘ translate T) (s,x)) +
      (∑ j, S.A j (s,x) (dx (u ∘ translate T) j (s,x))) +
        S.B (s,x) ((u ∘ translate T) (s,x)) = (F ∘ translate T) (s,x) := by
  have H := he (s+T,x) (translate_time hs)
  simp only [System.shift,add_sub_cancel_right] at H
  rw [translate_dt hT hu hs]
  exact H

theorem translate_joint (hu : ContDiffOn ℝ ∞ u (slab (2*T))) :
    ContDiffOn ℝ ∞ (u ∘ translate T) (centeredSlab T) :=
  hu.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
    (fun _ hp => translate_time hp.1)

end Curvature.Wave.Centered
