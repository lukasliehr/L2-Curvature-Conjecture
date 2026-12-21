import Curvature.Wave.Regularized.Operators
import Curvature.Wave.Regularized.Volterra

/-!
# One regularized solution at every Sobolev order

First step of `st:a3-linear-wave:euclidean`. The time-dependent bounded
ODE acts on the whole space at each order, with the original initial
value. Its uniqueness identifies adjacent orders on the entire interval.
No projection-range condition is imposed on the inverse coefficient.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Wave.System.Bounded

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ} (h : S.Bounded T lam Λ)

theorem regularized (N : ℕ) {u₀ : ∀ m : ℕ, H d q m} {f : ∀ m : ℕ, ℝ → H d q m}
    (h₀ : Compatible u₀)
    (hf : ∀ m, ContDiffOn ℝ ∞ (f m) (Icc 0 T))
    (hfc : ∀ t ∈ Icc 0 T, Compatible (fun m => f m t)) :
    ∃ u v : ∀ m : ℕ, ℝ → H d q m,
      (∀ m, u m 0 = u₀ m) ∧ (∀ m, ContDiffOn ℝ ∞ (u m) (Icc 0 T)) ∧
      (∀ m, ContinuousOn (v m) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, Compatible (fun m => u m t)) ∧
      (∀ t ∈ Icc 0 T, Compatible (fun m => v m t)) ∧
      ∀ m t, t ∈ Icc 0 T → HasDerivWithinAt (u m) (v m t) (Icc 0 T) t ∧
        h.solves (some N) m t (u (m+1) t) (v m t) (f m t) := by
  let g (m : ℕ) (t : ℝ) := h.inverse m t (f m t)
  have hg (m) : ContDiffOn ℝ ∞ (g m) (Icc 0 T) := (h.inverse_smooth m).clm_apply (hf m)
  choose u hu hs hd unique using fun m =>
    Regularized.evolution h.time (h.generator_smooth N m) (hg m) (u₀ m)
  let v (m : ℕ) (t : ℝ) := h.generator N m t (u m t) + g m t
  let i (m : ℕ) : H d q ↑(m+1 : ℕ) →L[ℝ] H d q m := lower (by simp)
  have hv (m : ℕ) : ContinuousOn (v m) (Icc 0 T) :=
    (((h.generator_smooth N m).clm_apply (hs m)).add (hg m)).continuousOn
  have he (m : ℕ) (t) (ht : t ∈ Icc 0 T) :
      i m (v (m+1) t) = h.generator N m t (i m (u (m+1) t)) + g m t := by
    have he' : i m (f (m+1) t) = f m t := hfc t ht m
    unfold i at he' ⊢
    unfold v g
    rw [map_add, h.lower_generator N (Nat.le_succ m) ht,
      h.lower_inverse (Nat.le_succ m) ht, he']
  have hc (t) (ht : t ∈ Icc 0 T) : Compatible (fun m => u m t) := by
    intro m
    refine unique m (fun s => i m (u (m+1) s)) ?_ ?_ ht
    · rw [hu]
      exact h₀ m
    · intro s hs
      rw [← he m s hs]
      exact (i m).hasFDerivAt.comp_hasDerivWithinAt s (hd (m+1) s hs)
  refine ⟨u,v,hu,hs,hv,hc,?_,?_⟩
  · intro t ht m
    have he' : i m (u (m+1) t) = u m t := hc t ht m
    exact (he m t ht).trans (by rw [he'])
  · intro m t ht
    refine ⟨hd m t ht,?_⟩
    have he' : lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) (u (m+1) t) = u m t := hc t ht m
    have hsolve := h.generator_solves N m ht (u (m+1) t) (f m t)
    rw [he'] at hsolve
    exact hsolve

end Curvature.Wave.System.Bounded
