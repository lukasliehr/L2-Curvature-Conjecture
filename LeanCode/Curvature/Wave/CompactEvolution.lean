import Curvature.Wave.Euclidean
import Curvature.Wave.CompactSlices

/-!
# Compactly supported smooth solutions of a linear system

Theorem 18.22 (`st:wave:euclidean-smooth`). The time slices have one
common compact support for the data, with no decay condition on the
other classical solution used in uniqueness.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ}
open Metric Sobolev

theorem compact_tower (hT : 0 < T) {F : Point d → Eucl q} {r : ℝ}
    (hF : ContDiffOn ℝ ∞ F (slab T))
    (hf : ∀ t ∈ Icc 0 T, ∀ x, r ≤ ‖x‖ → F (t,x) = 0) :
    ∃ f : Tower d q, (∀ m, ContDiffOn ℝ ∞ (f m) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, Compatible (fun m => f m t)) ∧
      ∀ m t, t ∈ Icc 0 T →
        (physical m (f m t) : Eucl d → Eucl q) =ᵐ[volume] fun x => F (t,x) := by
  let K := closedBall (0 : Eucl d) r
  have hc : IsCompact K := isCompact_closedBall _ _
  have hs : ∀ t ∈ Icc 0 T, ∀ x ∉ K, F (t,x) = 0 := by
    intro t ht x hx
    apply hf t ht x
    exact le_of_not_ge (by simpa [K] using hx)
  choose f v H using compact_slices hT hF hc hs
  have ha (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) := ((H m).2 t ht).2.1
  refine ⟨f,fun m => (H m).1,fun t ht m => ?_,ha⟩
  apply Hs.realPhysical_injective (Nat.cast_nonneg m)
  rw [physical_lower]
  exact Lp.ext ((ha (m+1) t ht).trans (ha m t ht).symm)

theorem System.Bounded.euclidean_smooth [NeZero d] (h : S.Bounded T lam Λ)
    {r : ℝ} {a : Eucl d → Eucl q} {F : Point d → Eucl q}
    (ha : ContDiff ℝ ∞ a) (hF : ContDiffOn ℝ ∞ F (slab T))
    (ha0 : ∀ x, r ≤ ‖x‖ → a x = 0)
    (hf : ∀ t ∈ Icc 0 T, ∀ x, r ≤ ‖x‖ → F (t,x) = 0) :
    ∃ U : Point d → Eucl q, ContDiffOn ℝ ∞ U (slab T) ∧ S.Solves T (slab T) U F ∧
      (∀ x, U (0,x) = a x) ∧
      (∀ t ∈ Icc 0 T, ∀ x, r + S.speed T lam * T + 1 ≤ ‖x‖ → U (t,x) = 0) ∧
      ∀ V, ContDiffOn ℝ 1 V (slab T) → S.Solves T (slab T) V F →
        (∀ x, V (0,x) = a x) → EqOn V U (slab T) := by
  obtain ⟨f,hs,hc,he⟩ := compact_tower h.time hF hf
  obtain ⟨w,_,hw,hw'⟩ := compact_tower h.time (F := fun p => a p.2)
    (ha.comp contDiff_snd).contDiffOn (fun _ _ => ha0)
  have ht := left_mem_Icc.mpr h.time.le
  obtain ⟨e⟩ := h.euclidean (hw 0 ht) hs hc
  have hi := e.initial_value a ha.continuous (hw' 0 0 ht).symm
  have hforce : EqOn e.force F (slab T) := by
    rintro ⟨t,x⟩ hu
    have H := (Continuous.ae_eq_iff_eq volume
      (slab_slice_continuous e.source_smooth.continuousOn hu)
      (slab_slice_continuous hF.continuousOn hu)).mp ((e.source t hu).trans (he 0 t hu))
    exact congrFun H x
  have eq : S.Solves T (slab T) e.solution F :=
    fun p hp => (e.pointwise p hp).trans (hforce hp)
  refine ⟨e.solution,e.joint,eq,congrFun hi,
    h.compact_support hF.continuousOn (Regular.of_smooth h.time e.joint) eq hf
      (fun x hx => (congrFun hi x).trans (ha0 x hx)),?_⟩
  intro V hv hvf hv₀
  exact h.unique_c1 hF.continuousOn hv hvf (e.joint.of_le (by simp)) eq
    (fun x => (hv₀ x).trans (congrFun hi x).symm)

end Curvature.Wave
