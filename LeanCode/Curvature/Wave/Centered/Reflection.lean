import Curvature.Wave.Centered.Shift

/-!
# Reflection of the homogeneous equation

The solution computed in negative time from the central datum becomes
a solution on the first half of the translated interval. One-sided
derivatives at both ends are handled by the interval chain rule.

See `st:einstein-b:local-linear`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ}
namespace Centered

variable {u : Point d → Eucl q}

def reflect (T : ℝ) (u : Point d → Eucl q) (p : Point d) := u (T-p.1,p.2)

private theorem reflect_mem {s : ℝ} (hs : s ∈ Icc 0 T) : T - s ∈ Icc 0 T :=
  ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩

theorem reflect_smooth (hu : ContDiffOn ℝ ∞ u (slab T)) :
    ContDiffOn ℝ ∞ (reflect T u) (slab T) :=
  hu.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hp => reflect_mem hp)

theorem reflect_dt (hT : 0 < T) (hu : ContDiffOn ℝ ∞ u (slab T))
    {s : ℝ} (hs : s ∈ Icc 0 T) (x : Eucl d) :
    dt T (reflect T u) (s,x) = -dt T u (T-s,x) := by
  have hd := (Regular.of_smooth hT hu).time (T-s,x) (reflect_mem hs)
  have he : HasDerivWithinAt (fun r : ℝ => T-r) (-1) (Icc 0 T) s :=
    ((hasDerivAt_id' s).const_sub T).hasDerivWithinAt
  have hi := hd.scomp_of_eq s he (fun _ => reflect_mem) rfl
  rw [neg_one_smul] at hi
  exact hi.derivWithin (uniqueDiffOn_Icc hT _ hs)

theorem reflect_solves (hT : 0 < T) (hu : ContDiffOn ℝ ∞ u (slab T))
    (he : S.backward.Solves T (slab T) u 0) :
    (S.shift T).Solves T (slab T) (reflect T u) 0 := by
  rintro ⟨s,x⟩ hs
  have H := he (T-s,x) (reflect_mem hs)
  simp only [System.backward,neg_sub,neg_apply,Finset.sum_neg_distrib,Pi.zero_apply] at H
  rw [reflect_dt hT hu hs]
  change S.A₀ (s-T,x) (-dt T u (T-s,x)) +
      (∑ j, S.A j (s-T,x) (dx u j (T-s,x))) + S.B (s-T,x) (u (T-s,x)) = 0
  rw [map_neg]
  exact (by rw [← neg_zero, ← H]; abel)

theorem solves_short (hT : 0 < T) (hu : ContDiffOn ℝ ∞ u (slab (2*T)))
    (he : S.Solves (2*T) (slab (2*T)) u 0) :
    S.Solves T (slab T) u 0 := by
  have hi : Icc 0 T ⊆ Icc 0 (2*T) := Icc_subset_Icc_right (by linarith)
  intro p hp
  have hd := (Regular.of_smooth (by positivity) hu).time p (hi hp)
  have ht : dt T u p = dt (2*T) u p := (hd.mono hi).derivWithin (uniqueDiffOn_Icc hT _ hp)
  rw [ht]
  exact he p (hi hp)

/-- Recover the central trace of the solution on the translated slab. -/
theorem middle {r : ℝ} (h : Centered S T lam Λ r) {v : Point d → Eucl q}
    (hu : ContDiffOn ℝ ∞ u (slab (2*T))) (he : (S.shift T).Solves (2*T) (slab (2*T)) u 0)
    (hv : ContDiffOn ℝ ∞ v (slab T)) (hf : S.backward.Solves T (slab T) v 0)
    (h₀ : ∀ x, u (0,x) = v (T,x)) (x : Eucl d) : u (T,x) = v (0,x) := by
  have hi : slab (d := d) T ⊆ slab (2*T) := fun _ hp =>
    Icc_subset_Icc_right (by linarith [h.time] : T ≤ 2*T) hp
  have hs := h.shift h.time (by linarith [h.time])
  have H := hs.unique_c1 (continuousOn_const (c := (0 : Eucl q)))
    ((hu.mono hi).of_le (by simp)) (solves_short h.time hu he)
    ((reflect_smooth hv).of_le (by simp)) (reflect_solves h.time hv hf)
    (fun y => by simpa [reflect] using h₀ y)
  simpa only [reflect,sub_self] using H
    (show (T,x) ∈ slab T from right_mem_Icc.mpr h.time.le)

end Centered
end Curvature.Wave
