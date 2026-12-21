import Curvature.Wave.Coefficients

/-!
# C¹ slab regularity for finite propagation

For `st:a3-linear-wave:euclidean` and `st:wave:euclidean-smooth`,
the derivative in time is the derivative within the full interval.
Spatial lines stay on their fixed slice even at either time face.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {T lam Λ t : ℝ} {S : System d q}

theorem slab_slice_continuous {E : Type*} [TopologicalSpace E] {f : Point d → E}
    (hf : ContinuousOn f (slab T)) (ht : t ∈ Icc 0 T) : Continuous (fun x => f (t,x)) :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)

namespace Regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point d → E}

theorem time_from_slab (hf : ContDiffOn ℝ 1 f (slab T)) {p : Point d} (hp : p ∈ slab T) :
    HasDerivWithinAt (fun s => f (s,p.2)) (fderivWithin ℝ f (slab T) p (1,0)) (Icc 0 T) p.1 := by
  have hd := (hf.differentiableOn one_ne_zero _ hp).hasFDerivWithinAt
  exact hd.comp_hasDerivWithinAt p.1
    (((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt)
    (fun s hs => hs)

theorem space_from_slab (hf : ContDiffOn ℝ 1 f (slab T)) {p : Point d} (hp : p ∈ slab T)
    (v : Eucl d) :
    HasDerivAt (fun r : ℝ => f (p.1,p.2 + r • v))
      (fderivWithin ℝ f (slab T) p (0,v)) 0 := by
  have hd := (hf.differentiableOn one_ne_zero _ hp).hasFDerivWithinAt
  have hc : HasDerivAt (fun r : ℝ => (p.1,p.2 + r • v)) (0,v) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℝ) p.1).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p.2)
  exact (hd.comp_hasDerivWithinAt_of_eq 0 (s := univ) hc.hasDerivWithinAt
    (fun _ _ => hp) (by simp)).hasDerivAt univ_mem

theorem of_contDiffOn (hT : 0 < T) (hf : ContDiffOn ℝ 1 f (slab T)) :
    Regular T (slab T) f := by
  have hd := hf.continuousOn_fderivWithin (slab_uniqueDiff hT) le_rfl
  refine ⟨hf.continuousOn,?_,?_,?_,?_⟩
  · intro p hp
    exact (time_from_slab hf hp).differentiableWithinAt.hasDerivWithinAt
  · intro j p hp
    exact (space_from_slab hf hp (EuclideanSpace.single j 1)).differentiableAt.hasDerivAt
  · refine (hd.clm_apply (continuousOn_const (c := (1,0)))).congr ?_
    exact fun p hp => (time_from_slab hf hp).derivWithin (uniqueDiffOn_Icc hT _ hp)
  · intro j
    refine (hd.clm_apply (continuousOn_const (c := (0,EuclideanSpace.single j 1)))).congr ?_
    exact fun p hp => (space_from_slab hf hp (EuclideanSpace.single j 1)).deriv

theorem of_smooth (hT : 0 < T) (hf : ContDiffOn ℝ ∞ f (slab T)) :
    Regular T (slab T) f :=
  of_contDiffOn hT (hf.of_le (by simp))

end Regular

theorem System.Bounded.regularOn (h : S.Bounded T lam Λ) : S.RegularOn T (slab T) :=
  ⟨h.time,⟨univ,isOpen_univ,(inter_univ _).symm⟩,
    Regular.of_smooth h.time h.A₀_smooth,fun j => Regular.of_smooth h.time (h.A_smooth j),
    h.B_smooth.continuousOn,h.A₀_sym,h.A_sym⟩

end Curvature.Wave
