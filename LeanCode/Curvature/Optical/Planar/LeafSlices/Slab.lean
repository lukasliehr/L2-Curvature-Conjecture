import Curvature.Fourier.TimeSlices.Slices
import Curvature.Optical.Planar.Weak.Classical
import Curvature.Heat.WeakGradient.Cutoff
import Curvature.Measure.Mollifier.Product
import Curvature.Sharp.Setting

/-!
# Spatial slices of weak identities on the slab

Step 1 of `st:fm095-1:leaf-slices`. The slicing theorem for spatial weak
derivatives holds for a.e. classes on the slab. Multiplication by the spatial
cut-offs makes the zero-order terms square integrable, since the coefficients
are continuous up to the caps. One conull set of times serves all cut-offs.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Planar.LeafSlices

open Sharp (X slab time openSlab)
open Heat.Plane.Exhaustion (χ radius)
open Sobolev (axis HasWeakDeriv)

variable {T : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {u v : Base → V}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem slab_leaf_mem (hu : MemLp u 2 (slab T)) :
    ∀ᵐ t ∂time T, MemLp (fun x => u (t,x)) 2 volume := by
  have he := hu.1.ae_eq_mk
  have h := Fourier.ProductL2.slice_mem (μ := time T) (ν := volume)
    hu.1.stronglyMeasurable_mk (hu.ae_eq he)
  filter_upwards [h,Measure.ae_ae_of_ae_prod he] with t ht ha
  exact ht.ae_eq (Filter.EventuallyEq.symm ha)

/-- Slicing of a spatial weak derivative for a.e. classes on the slab. -/
theorem space_slices (hu : MemLp u 2 (slab T)) (hv : MemLp v 2 (slab T)) (d : X) :
    HasWeakDeriv volume (openSlab T) [(0,d)] u v ↔
      ∀ᵐ t ∂time T, HasWeakDeriv volume ⊤ [d] (fun x => u (t,x)) (fun x => v (t,x)) := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  letI := FiniteDimensional.complete ℝ V
  have he := hu.1.ae_eq_mk
  have hd := hv.1.ae_eq_mk
  let I : TopologicalSpace.Opens ℝ := ⟨Ioo 0 T,isOpen_Ioo⟩
  have hI : (volume.restrict (I : Set ℝ)) = time T := (Sharp.time_open T).symm
  have h₁ : MemLp (hu.1.mk u) 2 ((volume.restrict (I : Set ℝ)).prod volume) := by
    rw [hI]
    exact hu.ae_eq he
  have h₂ : MemLp (hv.1.mk v) 2 ((volume.restrict (I : Set ℝ)).prod volume) := by
    rw [hI]
    exact hv.ae_eq hd
  have h : HasWeakDeriv volume (openSlab T) [(0,d)] (hu.1.mk u) (hv.1.mk v) ↔
      ∀ᵐ t ∂time T, HasWeakDeriv volume ⊤ [d] (fun x => hu.1.mk u (t,x))
        (fun x => hv.1.mk v (t,x)) := by
    rw [← hI]
    exact Fourier.TimeSlices.weak_space_slices h₁ h₂ hu.1.stronglyMeasurable_mk
      hv.1.stronglyMeasurable_mk d
  have hu' : u =ᵐ[volume.restrict (openSlab T)] hu.1.mk u := by rw [← Sharp.slab_open]; exact he
  have hv' : v =ᵐ[volume.restrict (openSlab T)] hv.1.mk v := by rw [← Sharp.slab_open]; exact hd
  have he' : ∀ᵐ t ∂time T, ∀ᵐ x ∂(volume : Measure X), u (t,x) = hu.1.mk u (t,x) :=
    Measure.ae_ae_of_ae_prod he
  have hd' : ∀ᵐ t ∂time T, ∀ᵐ x ∂(volume : Measure X), v (t,x) = hv.1.mk v (t,x) :=
    Measure.ae_ae_of_ae_prod hd
  constructor
  · intro hw
    have ht := h.mp (hw.congr hu' hv')
    filter_upwards [ht,he',hd'] with t ht ha hb
    exact ht.congr (ae_restrict_of_ae (Filter.EventuallyEq.symm ha))
      (ae_restrict_of_ae (Filter.EventuallyEq.symm hb))
  · intro ht
    refine (h.mpr ?_).congr hu'.symm hv'.symm
    filter_upwards [ht,he',hd'] with t ht ha hb
    exact ht.congr (ae_restrict_of_ae ha) (ae_restrict_of_ae hb)

theorem strip_ae : ∀ᵐ z ∂slab T, z ∈ strip T := by
  rw [Sharp.slab_closed]
  exact ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)

private theorem cut_bound {W : Type*} [NormedAddCommGroup W] {B : Base → W}
    (hB : ContinuousOn B (strip T)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip T, ‖χ n z.2‖ * ‖B z‖ ≤ C := by
  have hk : IsCompact (Icc 0 T ×ˢ Metric.closedBall (0 : X) (2 * radius n)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (hB.mono (prod_mono subset_rfl (subset_univ _)))
  refine ⟨max C 0,le_max_right _ _,fun z hz => ?_⟩
  by_cases hx : ‖z.2‖ ≤ 2 * radius n
  · refine (mul_le_mul (Heat.Plane.Exhaustion.bound n z.2)
      ((hC z ⟨hz.1,mem_closedBall_zero_iff.mpr hx⟩).trans (le_max_left _ _))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have h0 : χ n z.2 = 0 := by
      apply Sobolev.cutoff_zero
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Heat.Plane.Exhaustion.pos n).le),
        le_inv_mul_iff₀ (Heat.Plane.Exhaustion.pos n),mul_comm]
      exact (not_le.mp hx).le
    rw [h0,norm_zero,zero_mul]
    exact le_max_right _ _

private theorem spatial_deriv (n : ℕ) (z : Base) (i : Fin 2) :
    fderiv ℝ (fun y : Base => χ n y.2) z (0,axis i) = fderiv ℝ (χ n) z.2 (axis i) := by
  have h := (((Heat.Plane.Exhaustion.smooth n).differentiable (by simp) z.2).hasFDerivAt).comp z
    (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt
  exact congrArg (fun A => A (0,axis i)) h.fderiv

/-- One conull set of times serves all cut-offs and both directions. -/
theorem cut_slices {f : Base → V} {w : Fin 2 → Base → V} {B : Fin 2 → Base → V →L[ℝ] V}
    (hB : ∀ i, ContinuousOn (B i) (strip T)) (hf : MemLp f 2 (slab T))
    (hw : ∀ i, MemLp (w i) 2 (slab T))
    (h : ∀ i, HasWeakDeriv volume (openSlab T) [(0,axis i)] f (fun z => w i z - B i z (f z))) :
    ∀ᵐ t ∂time T, ∀ n i, HasWeakDeriv volume ⊤ [axis i] (fun x => χ n x • f (t,x))
      (fun x => χ n x • (w i (t,x) - B i (t,x) (f (t,x))) +
        fderiv ℝ (χ n) x (axis i) • f (t,x)) := by
  obtain ⟨M,hM,hd⟩ := Heat.Plane.Exhaustion.derivative_bound
  have hs (n) : ContDiff ℝ ∞ fun z : Base => χ n z.2 :=
    (Heat.Plane.Exhaustion.smooth n).comp contDiff_snd
  have hc (n) : AEStronglyMeasurable (fun z : Base => χ n z.2) (slab T) :=
    (hs n).continuous.aestronglyMeasurable
  have hB' (i) : AEStronglyMeasurable (B i) (slab T) := by
    rw [Sharp.slab_closed]
    exact (hB i).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hBf (i) : AEStronglyMeasurable (fun z => B i z (f z)) (slab T) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable ((hB' i).prodMk hf.1)
  have h₀ (n) : MemLp (fun z : Base => χ n z.2 • f z) 2 (slab T) := by
    refine MemLp.of_le_mul (c := 1) hf ((hc n).smul hf.1) (.of_forall fun z => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (Heat.Plane.Exhaustion.bound n z.2) (norm_nonneg _)
  have h₁ (n i) : MemLp (fun z : Base => χ n z.2 • w i z) 2 (slab T) := by
    refine MemLp.of_le_mul (c := 1) (hw i) ((hc n).smul (hw i).1) (.of_forall fun z => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (Heat.Plane.Exhaustion.bound n z.2) (norm_nonneg _)
  have h₂ (n i) : MemLp (fun z : Base => χ n z.2 • B i z (f z)) 2 (slab T) := by
    obtain ⟨C,_,hC⟩ := cut_bound (hB i) n
    refine MemLp.of_le_mul (c := C) hf ((hc n).smul (hBf i)) ?_
    filter_upwards [strip_ae (T := T)] with z hz
    rw [norm_smul]
    calc _ ≤ ‖χ n z.2‖ * (‖B i z‖ * ‖f z‖) :=
          mul_le_mul_of_nonneg_left ((B i z).le_opNorm _) (norm_nonneg _)
      _ = ‖χ n z.2‖ * ‖B i z‖ * ‖f z‖ := (mul_assoc _ _ _).symm
      _ ≤ C * ‖f z‖ := mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
  have h₃ (n i) : MemLp (fun z : Base => fderiv ℝ (χ n) z.2 (axis i) • f z) 2 (slab T) := by
    have hm : AEStronglyMeasurable (fun z : Base => fderiv ℝ (χ n) z.2 (axis i)) (slab T) :=
      ((((Heat.Plane.Exhaustion.smooth n).continuous_fderiv (by simp)).comp
        continuous_snd).clm_apply continuous_const).aestronglyMeasurable
    refine MemLp.of_le_mul (c := M) hf (hm.smul hf.1) (.of_forall fun z => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hd n z.2 i) (norm_nonneg _)
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ?_
  have hg : MemLp (fun z : Base => χ n z.2 • (w i z - B i z (f z)) +
      fderiv ℝ (χ n) z.2 (axis i) • f z) 2 (slab T) := by
    refine (((h₁ n i).sub (h₂ n i)).add (h₃ n i)).ae_eq (.of_forall fun z => ?_)
    change χ n z.2 • w i z - χ n z.2 • B i z (f z) + _ = _
    rw [← smul_sub]
  refine (space_slices (h₀ n) hg (axis i)).mp ?_
  have hm := (h i).mul_cutoff (hs n).contDiffOn
  exact hm.congr EventuallyEq.rfl (.of_forall fun z => by
    dsimp only
    rw [spatial_deriv])

end Curvature.Optical.Planar.LeafSlices
