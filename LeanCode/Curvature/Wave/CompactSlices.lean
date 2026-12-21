import Curvature.Wave.CompactSlices.Support

/-!
# Compact smooth slices as Sobolev curves

`st:fe020-3:compact-slices`. The construction works for any common compact
spatial support. It also applies to every time partial, giving a smooth
curve with all derivatives taken within the interval.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Wave
set_option maxHeartbeats 600000
open Sobolev

variable {d q : ℕ} {K : Set (Eucl d)} {a : Point d → Eucl q} {T t : ℝ}
    (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (slab T))
    (hK : IsCompact K) (hz : ∀ t ∈ Icc 0 T, ∀ x ∉ K, a (t,x) = 0)

namespace CompactSlices

private def supportedCurve (m k : ℕ) (s : ℝ) : supported K m q := by
  let h := boundedMixed_of_support hT ha hK hz
  refine ⟨h.curve hT ha m k s, fun x hx => ?_⟩
  by_cases hs : s ∈ Icc 0 T
  · rw [h.field_curve hT ha m k hs]
    exact timePartial_zero_off hz k hs x hx
  · rw [BoundedMixed.curve, dif_neg hs]
    rfl

private theorem subspace_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Submodule ℝ X} {f : ℝ → F} {v : F}
    (hd : HasDerivWithinAt (fun s => (f s).val) v.val (Icc 0 T) t) :
    HasDerivWithinAt f v (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hd ⊢
  exact hd

private theorem lift_derivative {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Submodule ℝ X}
    (P : F →L[ℝ] Y) {f : ℝ → F} {v : F}
    (hd : HasDerivWithinAt (fun s => (f s).val) v.val (Icc 0 T) t) :
    HasDerivWithinAt (fun s => P (f s)) (P v) (Icc 0 T) t :=
  P.hasFDerivAt.comp_hasDerivWithinAt t (subspace_derivative hd)

/-- Class of a slice of the k-th time partial. -/
def slice (m k : ℕ) (s : ℝ) : H d q m := toH hK (supportedCurve hT ha hK hz m k s)

theorem slice_ae (m k : ℕ) (ht : t ∈ Icc 0 T) :
    (physical m (slice hT ha hK hz m k t) : Eucl d → Eucl q) =ᵐ[volume]
      (fun x => timePartial T k a (t,x)) := by
  refine (toH_ae hK _).trans ?_
  exact EventuallyEq.of_eq ((boundedMixed_of_support hT ha hK hz).field_curve hT ha m k ht)

theorem slice_partial (m k : ℕ) (ht : t ∈ Icc 0 T)
    (α : MultiIndex d) (hα : (∑ i, α i) ≤ m) :
    (partialL α hα (slice hT ha hK hz m k t) : Eucl d → Eucl q) =ᵐ[volume]
      Mixed.derivs axis α (fun x => timePartial T k a (t,x)) :=
  partialL_ae (smooth_slice (smooth_timePartial hT ha k) ht) (slice_ae hT ha hK hz m k ht) α hα

theorem slice_derivative (m k : ℕ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (slice hT ha hK hz m k) (slice hT ha hK hz m (k+1) t) (Icc 0 T) t :=
  lift_derivative (F := supported K m q) (Y := H d q m) (toH hK)
    (f := supportedCurve hT ha hK hz m k) (v := supportedCurve hT ha hK hz m (k+1) t)
    ((boundedMixed_of_support hT ha hK hz).curve_derivative hT ha m k ht)

theorem slice_jet (m : ℕ) :
    Time.IsJet (Icc 0 T) ⊤ (slice hT ha hK hz m 0) (slice hT ha hK hz m) where
  base _ _ := rfl
  continuous k _ _ ht := (slice_derivative hT ha hK hz m k ht).continuousWithinAt
  derivative k _ _ ht := slice_derivative hT ha hK hz m k ht

end CompactSlices

open CompactSlices

include hT ha hK hz in
theorem compact_slices (m : ℕ) :
    ∃ U V : ℝ → H d q m, ContDiffOn ℝ ∞ U (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt U (V t) (Icc 0 T) t ∧
        (physical m (U t) : Eucl d → Eucl q) =ᵐ[volume] (fun x => a (t,x)) ∧
        (physical m (V t) : Eucl d → Eucl q) =ᵐ[volume] (fun x => dt T a (t,x)) ∧
        ∀ (α : MultiIndex d) (hα : (∑ i, α i) ≤ m),
          (partialL α hα (U t) : Eucl d → Eucl q) =ᵐ[volume]
            Mixed.derivs axis α (fun x => a (t,x)) := by
  refine ⟨slice hT ha hK hz m 0, slice hT ha hK hz m 1,
    (Time.contDiffOn_iff_jet (uniqueDiffOn_Icc hT)).mpr ⟨_,slice_jet hT ha hK hz m⟩,
    fun t ht => ⟨slice_derivative hT ha hK hz m 0 ht, ?_, ?_, ?_⟩⟩
  · simpa only [timePartial, iteratedDerivWithin_zero] using slice_ae hT ha hK hz m 0 ht
  · simpa only [timePartial, iteratedDerivWithin_one, dt] using slice_ae hT ha hK hz m 1 ht
  · intro α hα
    simpa only [timePartial, iteratedDerivWithin_zero] using slice_partial hT ha hK hz m 0 ht α hα

end Curvature.Wave
