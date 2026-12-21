import Curvature.Wave.Representatives.Partials

/-!
# From physical classes to the pointwise wave equation

Project a single unregularized equation to physical L². On each slice
the residual is continuous and vanishes almost everywhere. Full support
of Euclidean volume then gives the equation at every spatial point.

See `st:a3-linear-wave:euclidean`.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Wave

open Multipliers (mulH)

variable {d q m : ℕ}

private theorem physical_add {x y : H d q m} {X Y : Eucl d → Eucl q}
    (hx : X =ᵐ[volume] physical m x) (hy : Y =ᵐ[volume] physical m y) :
    (fun z => X z + Y z) =ᵐ[volume] physical m (x+y) := by
  rw [map_add]
  exact (hx.add hy).trans (Lp.coeFn_add _ _).symm

private theorem physical_sum {x : Fin d → H d q m} {X : Fin d → Eucl d → Eucl q}
    (hx : ∀ i, X i =ᵐ[volume] physical m (x i)) :
    (fun z => ∑ i, X i z) =ᵐ[volume] physical m (∑ i, x i) := by
  have he : physical m (∑ i, x i) = ∑ i, physical m (x i) := map_sum _ _ _
  rw [he]
  refine EventuallyEq.trans ?_ (Lp.coeFn_finsetSum _ _).symm
  filter_upwards [ae_all_iff.mpr hx] with z hz
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hz i

private theorem physical_mul (A : Multipliers.Field d m q) {B : Eucl d → Operator q}
    (he : smoothBounded.field A = B) {x : H d q m} {X : Eucl d → Eucl q}
    (hx : X =ᵐ[volume] physical m x) :
    (fun z => B z (X z)) =ᵐ[volume] physical m (mulH m A x) := by
  refine EventuallyEq.trans ?_ (Multipliers.mulH_ae A x).symm
  filter_upwards [hx] with z hz
  rw [hz,he]

namespace System.Bounded

variable {S : System d q} {T lam Λ t : ℝ} (h : S.Bounded T lam Λ)
    {U F : Point d → Eucl q} {u v f : ∀ m : ℕ, ℝ → H d q m}

private theorem slice_residual (ht : t ∈ Icc 0 T)
    (hu : Compatible (fun m => u m t))
    (hval : (fun x => U (t,x)) =ᵐ[volume] physical 0 (u 0 t))
    (htime : (fun x => dt T U (t,x)) =ᵐ[volume] physical 0 (v 0 t))
    (hspace : ∀ j, (fun x => dx U j (t,x)) =ᵐ[volume]
      physical 0 (spatialPartial 0 j (u 1 t)))
    (hforce : (fun x => F (t,x)) =ᵐ[volume] physical 0 (f 0 t))
    (he : h.solves none 0 t (u 1 t) (v 0 t) (f 0 t)) :
    (fun x => S.A₀ (t,x) (dt T U (t,x)) + (∑ j, S.A j (t,x) (dx U j (t,x))) +
      S.B (t,x) (U (t,x))) =ᵐ[volume] fun x => F (t,x) := by
  have ha := physical_mul (h.a₀ 0 t) (h.A₀_bounded.field_zero h.time h.A₀_smooth 0 ht) htime
  have hb := physical_mul (h.b 0 t) (h.B_bounded.field_zero h.time h.B_smooth 0 ht) hval
  have hj (j : Fin d) :=
    physical_mul (h.a j 0 t) ((h.A_bounded j).field_zero h.time (h.A_smooth j) 0 ht) (hspace j)
  have he' := (h.unprojected _ _ _ _ _).mp he
  rw [h.principal_apply] at he'
  have hu' : lower (by simp : (↑(0:ℕ) : ℝ) ≤ ↑(0+1:ℕ)) (u 1 t) = u 0 t := hu 0
  rw [hu',← add_assoc] at he'
  refine EventuallyEq.trans ?_ hforce.symm
  rw [← he']
  exact physical_add (physical_add ha (physical_sum hj)) hb

theorem pointwise [NeZero d] (hU : ContDiffOn ℝ ∞ U (slab T))
    (hF : ContDiffOn ℝ ∞ F (slab T))
    (hu : ∀ t ∈ Icc 0 T, Compatible (fun m => u m t))
    (hv : ∀ t ∈ Icc 0 T, Compatible (fun m => v m t))
    (hr : ∀ t ∈ Icc 0 T, (fun x => U (t,x)) =ᵐ[volume] physical 0 (u 0 t))
    (hfr : ∀ t ∈ Icc 0 T, (fun x => F (t,x)) =ᵐ[volume] physical 0 (f 0 t))
    (hd : ∀ m t, t ∈ Icc 0 T → HasDerivWithinAt (u m) (v m t) (Icc 0 T) t)
    (he : ∀ t ∈ Icc 0 T, h.solves none 0 t (u 1 t) (v 0 t) (f 0 t)) :
    S.Solves T (slab T) U F := by
  rintro ⟨t,x⟩ ht
  have ht' : t ∈ Icc 0 T := ht
  have hdt := slice_time_partial h.time hU hu hr ht' (hv t ht') (fun m => hd m t ht')
  have hdx := slice_spatial_partial hU ht' (hu t ht') (hr t ht')
  have hae := h.slice_residual (u := u) (v := v) (f := f) (U := U) (F := F)
    ht' (hu t ht') (hr t ht') hdt hdx (hfr t ht') (he t ht')
  have reg := Regular.of_smooth h.time hU
  have hc : ContinuousOn (fun p => S.A₀ p (dt T U p) + (∑ j, S.A j p (dx U j p)) +
      S.B p (U p)) (slab T) :=
    ((h.A₀_smooth.continuousOn.clm_apply reg.dt_cont).add
      (continuousOn_finsetSum _ fun j _ =>
        (h.A_smooth j).continuousOn.clm_apply (reg.dx_cont j))).add
      (h.B_smooth.continuousOn.clm_apply hU.continuousOn)
  exact congrFun ((Continuous.ae_eq_iff_eq volume (slab_slice_continuous hc ht')
    (slab_slice_continuous hF.continuousOn ht')).mp hae) x

end System.Bounded
end Curvature.Wave
