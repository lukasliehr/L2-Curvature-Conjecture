import Curvature.Wave.Representatives.Higher
import Curvature.Wave.EuclideanCone.Regular

/-!
# Realization of slice derivatives

Use bounded point evaluation to pass through time differentiation.
For a spatial partial use uniqueness of weak derivatives on each slice.
Neither argument takes an uncountable intersection of full-measure sets.

See `st:a3-linear-wave:euclidean`.
-/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff
noncomputable section

namespace Curvature.Wave

open Sobolev

variable {d q : ℕ} {T t : ℝ} {U : Point d → Eucl q}
    {u v : ∀ m : ℕ, ℝ → H d q m}

theorem slice_spatial_partial (hU : ContDiffOn ℝ ∞ U (slab T))
    (ht : t ∈ Icc 0 T) (hu : Compatible (fun m => u m t))
    (hr : (fun x => U (t,x)) =ᵐ[volume] physical 0 (u 0 t)) (j : Fin d) :
    (fun x => dx U j (t,x)) =ᵐ[volume] physical 0 (spatialPartial 0 j (u 1 t)) := by
  let G (x : Eucl d) := U (t,x)
  have hc : ContDiff ℝ ∞ G := smooth_slice hU ht
  have he (x : Eucl d) : dx U j (t,x) = fderiv ℝ G x (axis j) :=
    (((hc.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (axis j)) :
      HasDerivAt (fun s : ℝ => G (x + s • axis j)) _ 0).deriv
  have hw := spatialPartial_weak 0 j (u 1 t)
  have h₀ : physical 1 (u 1 t) = physical 0 (u 0 t) := hu.physical_eq 1
  rw [h₀] at hw
  have hg : ContDiffOn ℝ 1 G (⊤ : TopologicalSpace.Opens (Eucl d)) :=
    (hc.of_le (by simp)).contDiffOn
  have hs := hasWeakDeriv_of_contDiffOn (μ := volume) hg (axis j)
  refine EventuallyEq.trans (Eventually.of_forall he) ?_
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using
    (hs.congr (ae_restrict_of_ae hr) EventuallyEq.rfl).unique hw

variable [NeZero d]

theorem slice_time_partial (hT : 0 < T) (hU : ContDiffOn ℝ ∞ U (slab T))
    (hu : ∀ s ∈ Icc 0 T, Compatible (fun m => u m s))
    (hr : ∀ s ∈ Icc 0 T, (fun x => U (s,x)) =ᵐ[volume] physical 0 (u 0 s))
    (ht : t ∈ Icc 0 T) (hv : Compatible (fun m => v m t))
    (hd : ∀ m, HasDerivWithinAt (u m) (v m t) (Icc 0 T) t) :
    (fun x => dt T U (t,x)) =ᵐ[volume] physical 0 (v 0 t) := by
  let m := d+1
  have hm : (d : ℝ)/2 < (m : ℝ) := by
    unfold m
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) d)]
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      (fun x => U (s,x)) = Hs.realRepresentative (u m s) := by
    apply Hs.realRepresentative_unique (hs₀ := Nat.cast_nonneg m) hm _
      (slab_slice_continuous hU.continuousOn hs)
    have h₀ : physical m (u m s) = physical 0 (u 0 s) := (hu s hs).physical_eq m
    exact (hr s hs).trans (EventuallyEq.of_eq (congrArg (fun w : L d q => ⇑w) h₀.symm))
  have hv' : physical m (v m t) = physical 0 (v 0 t) := hv.physical_eq m
  rw [← hv']
  refine EventuallyEq.trans (Eventually.of_forall ?_)
    (Hs.realRepresentative_ae hm (v m t) (Nat.cast_nonneg m))
  intro x
  let P : H d q m →L[ℝ] Eucl q :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp (representativeMap hm)
  have hdx : HasDerivWithinAt (fun s => U (s,x)) (Hs.realRepresentative (v m t) x) (Icc 0 T) t :=
    (P.hasFDerivAt.comp_hasDerivWithinAt t (hd m)).congr_of_mem
      (fun s hs => congrFun (he s hs) x) ht
  exact hdx.derivWithin (uniqueDiffOn_Icc hT _ ht)

end Curvature.Wave
