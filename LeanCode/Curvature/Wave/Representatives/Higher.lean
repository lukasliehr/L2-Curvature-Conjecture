import Curvature.Wave.Regularized.Coefficients

/-!
# Higher time regularity in every Sobolev order

For `st:a3-linear-wave:euclidean`, invert the leading coefficient in the
unprojected equation. The resulting smooth family of bounded operators
gives the evolution used for simultaneous time bootstrapping.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Wave
open Sobolev

variable {d q : ℕ}

theorem Compatible.physical_eq {w : ∀ m : ℕ, H d q m} (hw : Compatible w) (m : ℕ) :
    physical m (w m) = physical 0 (w 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine Eq.trans ?_ ih
    rw [← hw m,physical,physical,physical_lower]

namespace System.Bounded

open Multipliers (mulH)

variable {S : System d q} {T lam Λ : ℝ} (h : S.Bounded T lam Λ)
    {u v f : ∀ m : ℕ, ℝ → H d q m}

private theorem isolate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J A : E →L[ℝ] E) (x b y : E) (Z : Fin d → E) (h : J (A x) = x)
    (he : A x + ((∑ j, Z j) + b) = y) :
    x = J y + (∑ j, -J (Z j)) + -(J b) := by
  rw [← he,map_add,map_add,h,map_sum,Finset.sum_neg_distrib]
  abel

private theorem isolated_derivative {t : ℝ} (ht : t ∈ Icc 0 T)
    (hu : Compatible (fun m => u m t)) (m : ℕ)
    (he : h.solves none m t (u (m+1) t) (v m t) (f m t)) :
    v m t = h.inverse m t (f m t) +
      (∑ j, -h.inverse m t (mulH m (h.a j m t) (spatialPartial m j (u (m+1) t)))) +
      -(h.inverse m t (mulH m (h.b m t) (u m t))) := by
  have he' := (h.unprojected _ _ _ _ _).mp he
  rw [h.principal_apply] at he'
  have hu' : lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) (u (m+1) t) = u m t := hu m
  rw [hu'] at he'
  exact isolate (h.inverse m t) (mulH m (h.a₀ m t)) (v m t)
    (mulH m (h.b m t) (u m t)) (f m t)
    (fun j => mulH m (h.a j m t) (spatialPartial m j (u (m+1) t)))
    (h.inverse_cancel m ht _) he'

theorem evolves (hu : ∀ t ∈ Icc 0 T, Compatible (fun m => u m t))
    (hf : ∀ m, ContDiffOn ℝ ∞ (f m) (Icc 0 T))
    (hd : ∀ m t, t ∈ Icc 0 T → HasDerivWithinAt (u m) (v m t) (Icc 0 T) t)
    (he : ∀ m t, t ∈ Icc 0 T → h.solves none m t (u (m+1) t) (v m t) (f m t)) :
    Evolves T u := by
  intro m
  refine ⟨fun t => h.inverse m t (f m t),
    fun j t => -((h.inverse m t).comp (mulH m (h.a j m t))),
    fun t => -((h.inverse m t).comp (mulH m (h.b m t))),
    (h.inverse_smooth m).clm_apply (hf m),
    fun j => ((h.inverse_smooth m).clm_comp (h.spatial_smooth j m)).neg,
    ((h.inverse_smooth m).clm_comp (h.zeroth_smooth m)).neg, ?_⟩
  intro t ht
  have hv := hd m t ht
  rw [h.isolated_derivative (u := u) (v := v) (f := f) ht (hu t ht) m (he m t ht)] at hv
  exact hv

theorem higher_time (hu : ∀ t ∈ Icc 0 T, Compatible (fun m => u m t))
    (hf : ∀ m, ContDiffOn ℝ ∞ (f m) (Icc 0 T))
    (hd : ∀ m t, t ∈ Icc 0 T → HasDerivWithinAt (u m) (v m t) (Icc 0 T) t)
    (he : ∀ m t, t ∈ Icc 0 T → h.solves none m t (u (m+1) t) (v m t) (f m t)) :
    (∀ m, ContDiffOn ℝ ∞ (u m) (Icc 0 T)) ∧ ∀ m, ContDiffOn ℝ ∞ (v m) (Icc 0 T) := by
  have hs := (h.evolves hu hf hd he).smooth h.time
  refine ⟨hs, fun m => ?_⟩
  have hi := uniqueDiffOn_Icc h.time
  exact ((hs m).derivWithin hi (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).congr
    fun t ht => ((hd m t ht).derivWithin (hi t ht)).symm

end System.Bounded
end Curvature.Wave
