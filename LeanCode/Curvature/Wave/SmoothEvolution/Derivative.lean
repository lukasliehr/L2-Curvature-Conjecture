import Curvature.Wave.Projection
import Curvature.Sobolev.RealEmbedding

/-!
# Real partial derivative operators on all Sobolev orders

For `st:fm020-2:smooth-evolution` and `st:a3-linear-wave:multipliers`,
use the exact Fourier multiplier estimate instead of an integer-order
norm comparison. The same operator gives the weak derivative after
passing to physical classes.
-/

open Filter MeasureTheory FourierTransform
noncomputable section

namespace Curvature.Wave
open Sobolev

variable {d q : ℕ} {s r : ℝ} {m : ℕ}

/-- The physical realization of an integer order. -/
abbrev physical (m : ℕ) {d q : ℕ} : H d q m →L[ℝ] L d q :=
  Hs.realPhysical (Nat.cast_nonneg m)

theorem physical_bound (u : H d q m) : ‖physical m u‖ ≤ ‖u‖ :=
  (Hs.realPhysical_norm _ _).trans_le (Hs.physical_norm_le _ _)

theorem physical_lower (hr : 0 ≤ r) (h : r ≤ s) (u : H d q s) :
    Hs.realPhysical hr (lower h u) = Hs.realPhysical (hr.trans h) u := by
  apply embedL2_injective
  rw [Hs.embedL2_realPhysical, Hs.embedL2_realPhysical]
  apply (Lp.fourierTransformₗᵢ (Domain d) (Complexified (Eucl q))).injective
  apply Lp.ext
  exact ((Hs.fourier_physical hr (lower h u).val).trans (lower_frequency h u)).trans
    (Hs.fourier_physical (hr.trans h) u.val).symm

private theorem frequency_real_smul (c : ℝ) (u : H d q s) :
    (c • u : H d q s).val.frequency =ᵐ[volume] c • u.val.frequency := by
  filter_upwards [Lp.coeFn_smul c u.val.stored] with ξ hξ
  change weight ξ ^ (-s) • (c • u.val.stored) ξ = _
  rw [hξ, Pi.smul_apply, smul_comm]
  rfl

/-- The order-shifting symbol as a bounded real-linear map. -/
def derivativeOp (s : ℝ) (α : MultiIndex d) {q : ℕ} :
    H d q s →L[ℝ] H d q (s - ((∑ i, α i : ℕ) : ℝ)) := by
  let D : H d q s →ₗ[ℝ] H d q (s - ((∑ i, α i : ℕ) : ℝ)) :=
    { toFun := Hs.realPartialClass α
      map_add' := by
        intro u v
        apply Subtype.ext
        apply Hs.frequency_ext
        refine (Hs.frequency_partialClass α (u.val + v.val)).trans
          (EventuallyEq.trans ?_ (Hs.frequency_add (Hs.partialClass α u.val)
            (Hs.partialClass α v.val)).symm)
        filter_upwards [Hs.frequency_add u.val v.val, Hs.frequency_partialClass α u.val,
          Hs.frequency_partialClass α v.val] with ξ hξ hu hv
        rw [Pi.add_apply, hu, hv, Hs.derivativeFrequency, hξ, Pi.add_apply, smul_add]
        rfl
      map_smul' := by
        intro c u
        apply Subtype.ext
        apply Hs.frequency_ext
        refine (Hs.frequency_partialClass α (c • u : H d q s).val).trans
          (EventuallyEq.trans ?_ (frequency_real_smul c (Hs.realPartialClass α u)).symm)
        filter_upwards [frequency_real_smul c u, Hs.frequency_partialClass α u.val] with ξ hξ hu
        change Hs.derivativeFrequency α (c • u : H d q s).val ξ =
          c • (Hs.partialClass α u.val).frequency ξ
        rw [hu, Hs.derivativeFrequency, Hs.derivativeFrequency, hξ, Pi.smul_apply, smul_comm] }
  exact D.mkContinuous 1 fun u => by rw [one_mul]; exact Hs.norm_partialClass_le α u.val

theorem derivativeOp_bound (α : MultiIndex d) (u : H d q s) :
    ‖derivativeOp s α u‖ ≤ ‖u‖ := Hs.norm_partialClass_le α u.val

theorem derivativeOp_weak (hs : 0 ≤ s) (α : MultiIndex d) (h : 0 ≤ s - ((∑ i, α i : ℕ) : ℝ))
    (u : H d q s) :
    HasWeakPartial ⊤ α (Hs.realPhysical hs u) (Hs.realPhysical h (derivativeOp s α u)) := by
  rw [real_weakPartial_fourier,Hs.embedL2_realPhysical,Hs.embedL2_realPhysical]
  refine ((Hs.fourier_physical h (derivativeOp s α u).val).trans
    (Hs.frequency_partialClass α u.val)).trans ?_
  filter_upwards [Hs.fourier_physical hs u.val] with ξ hξ
  rw [hξ]
  rfl

/-- A spatial partial from order s+1 into order s. -/
def spatialD (s : ℝ) (j : Fin d) {q : ℕ} : H d q (s+1) →L[ℝ] H d q s :=
  (lower (r := s) (s := s+1 - ((∑ i, (Pi.single j 1 : MultiIndex d) i : ℕ) : ℝ))
    (by simp)).comp (derivativeOp (s+1) (Pi.single j 1))

theorem spatialD_bound (j : Fin d) (u : H d q (s+1)) :
    ‖spatialD s j u‖ ≤ ‖u‖ := by
  rw [spatialD, ContinuousLinearMap.comp_apply]
  refine (lower_bound _ _).trans ?_
  exact derivativeOp_bound (Pi.single j 1) u

theorem spatialD_weak (hs : 0 ≤ s) (j : Fin d) (u : H d q (s+1)) :
    HasWeakDeriv volume ⊤ [axis j] (Hs.realPhysical (add_nonneg hs zero_le_one) u)
      (Hs.realPhysical hs (spatialD s j u)) := by
  rw [← List.perm_singleton.mp (single_coordinate_perm j).symm,
    spatialD, ContinuousLinearMap.comp_apply, physical_lower]
  exact derivativeOp_weak _ _ _ _

/-- The spatial partial in physical L². -/
def partialL (α : MultiIndex d) (ha : (∑ i, α i) ≤ m) {q : ℕ} : H d q m →L[ℝ] L d q :=
  (Hs.realPhysical (sub_nonneg.mpr (Nat.cast_le.mpr ha))).comp (derivativeOp m α)

theorem partialL_weak (α : MultiIndex d) (ha : (∑ i, α i) ≤ m) (u : H d q m) :
    HasWeakPartial ⊤ α (physical m u) (partialL α ha u) :=
  derivativeOp_weak _ _ _ _

theorem partialL_bound (α : MultiIndex d) (ha : (∑ i, α i) ≤ m) (u : H d q m) :
    ‖partialL α ha u‖ ≤ ‖u‖ := by
  rw [partialL, ContinuousLinearMap.comp_apply, Hs.realPhysical_norm]
  refine (Hs.physical_norm_le _ _).trans ?_
  exact derivativeOp_bound α u

end Curvature.Wave
