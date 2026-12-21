import Curvature.Wave.Regularized.Coefficients
import Curvature.Wave.SupportBound.Lower

/-!
# Frequency regularization across Sobolev orders

Use the projection as a bounded map from order m to order m+1.
An inclusion back down recovers the original projection. The generator
therefore acts on the entire space and restricts to the same operator
under every order inclusion.

See `st:a3-linear-wave:euclidean`.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Wave

open Sobolev

variable {d q n m : ℕ}

namespace Regularized

/-- Cut off and gain one derivative, with natural-number indexing. -/
def gain (N m : ℕ) {d q : ℕ} : H d q m →L[ℝ] H d q ↑(m+1 : ℕ) :=
  Projection.cut N (by simp)

theorem gain_norm (N : ℕ) (u : H d q m) :
    ‖gain N m u‖ ≤ (N : ℝ) * ‖u‖ :=
  Projection.cut_bound N (by simp : (↑(m+1 : ℕ) : ℝ) ≤ m+1) u

theorem gain_frequency (N : ℕ) (u : H d q m) :
    (gain N m u).val.frequency =ᵐ[volume] Projection.cutoff N u :=
  Projection.cut_ae N (by simp : (↑(m+1 : ℕ) : ℝ) ≤ m+1) u

theorem gain_lower (N m : ℕ) (u : H d q ↑(m+1 : ℕ)) :
    gain N m (lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) u) = project N ↑(m+1 : ℕ) u := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine (gain_frequency _ _).trans (EventuallyEq.trans ?_ (project_frequency N u).symm)
  filter_upwards [lower_frequency (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) u] with ξ hξ
  rw [Projection.cutoff,Projection.cutoff,hξ]

theorem lower_gain (N : ℕ) (hnm : n ≤ m) (u : H d q m) :
    lower (Nat.cast_le.mpr (Nat.succ_le_succ hnm)) (gain N m u) =
      gain N n (lower (Nat.cast_le.mpr hnm) u) := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine ((lower_frequency _ _).trans (gain_frequency N u)).trans
    (EventuallyEq.trans ?_ (gain_frequency _ _).symm)
  filter_upwards [lower_frequency (Nat.cast_le.mpr hnm) u] with ξ hξ
  rw [Projection.cutoff,Projection.cutoff,hξ]

end Regularized

namespace System.Bounded

open Multipliers (mulH lower_mulH)
open Regularized

variable {S : System d q} {T lam Λ t : ℝ} (h : S.Bounded T lam Λ)

theorem lower_principal (hnm : n ≤ m) (ht : t ∈ Icc 0 T) (u : H d q ↑(m+1 : ℕ)) :
    lower (Nat.cast_le.mpr hnm) (h.principal m t u) =
      h.principal n t (lower (Nat.cast_le.mpr (Nat.succ_le_succ hnm)) u) := by
  rw [h.principal_apply,h.principal_apply,map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (map_sum (lower (d := d) (q := q) (Nat.cast_le.mpr hnm))
      (fun j => mulH m (h.a j m t) (spatialPartial m j u)) Finset.univ).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : smoothBounded.field (h.a j m t) = smoothBounded.field (h.a j n t) := by
      rw [a,a,BoundedMixed.field_zero _ _ _ _ ht,BoundedMixed.field_zero _ _ _ _ ht]
    exact (lower_mulH hnm he _).trans (congrArg (⇑(mulH n (h.a j n t)))
      (lower_spatialPartial hnm j u))
  · have he : smoothBounded.field (h.b m t) = smoothBounded.field (h.b n t) := by
      rw [b,b,BoundedMixed.field_zero _ _ _ _ ht,BoundedMixed.field_zero _ _ _ _ ht]
    refine (lower_mulH hnm he _).trans (congrArg (⇑(mulH n (h.b n t))) ?_)
    exact (lower_lower _ _ u).trans (lower_lower _ _ u).symm

/-- The order-zero-in-space operator of the regularized ODE. Both
projections surround the full spatial expression. -/
def generator (N m : ℕ) (t : ℝ) : H d q m →L[ℝ] H d q m :=
  -((h.inverse m t).comp ((project N m).comp ((h.principal m t).comp (gain N m))))

theorem generator_apply (N m : ℕ) (t : ℝ) (u : H d q m) :
    h.generator N m t u =
      -(h.inverse m t (project N m (h.principal m t (gain N m u)))) := rfl

theorem generator_smooth (N m : ℕ) :
    ContDiffOn ℝ ∞ (h.generator N m) (Icc 0 T) :=
  ((h.inverse_smooth m).clm_comp (contDiffOn_const.clm_comp
    ((h.principal_smooth m).clm_comp contDiffOn_const))).neg

theorem lower_generator (N : ℕ) (hnm : n ≤ m) (ht : t ∈ Icc 0 T) (u : H d q m) :
    lower (Nat.cast_le.mpr hnm) (h.generator N m t u) =
      h.generator N n t (lower (Nat.cast_le.mpr hnm) u) := by
  rw [h.generator_apply,h.generator_apply,map_neg,h.lower_inverse hnm ht,
    lower_project,h.lower_principal hnm ht,lower_gain N hnm]

theorem generator_solves (N m : ℕ) (ht : t ∈ Icc 0 T) (u : H d q ↑(m+1 : ℕ)) (f : H d q m) :
    h.solves (some N) m t u
      (h.generator N m t (lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) u) + h.inverse m t f) f := by
  rw [solves,h.generator_apply,gain_lower,map_add,map_neg,
    h.cancel_inverse m ht,h.cancel_inverse m ht]
  change -project N m (h.principal m t (project N ↑(m+1 : ℕ) u)) + f +
    project N m (h.principal m t (project N ↑(m+1 : ℕ) u)) = f
  abel

end System.Bounded
end Curvature.Wave
