import Curvature.Optical.ParallelFrame.RaySup.Pairing
import Curvature.Optical.Lapse.Pairing.Bundle

/-!
# Smooth sections of a metric bundle on the closed slab

For `st:fm096-1:ray-sup` use local representatives of the section
and the covariant derivative at either cap. Metric compatibility is
needed only at points of the given strip. The derivative pairings
are smooth in every such representative.
-/

open Filter MeasureTheory Module Set Bundle FiberBundle Manifold IsManifold
open scoped Bundle ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.RaySup

local notation "I" => 𝓘(ℝ,Base)

variable {s : ℝ} {V : Base → Type*} [∀ z, NormedAddCommGroup (V z)]
    [∀ z, InnerProductSpace ℝ (V z)] {F : ∀ z, V z} {D : Derivative V}

def direction (v : Base) (z : Base) : TangentSpace I z := v

set_option backward.isDefEq.respectTransparency false in
theorem direction_smooth (v : Base) :
    ContMDiff I (I).tangent ∞ (fun z => TotalSpace.mk' Base z (direction v z)) := by
  let f : Base → ModelProd Base Base := fun z => (z,v)
  have hf : ContMDiff I ((I).prod I) ∞ f := by
    convert! (show ContMDiff I ((I).prod I) ∞ (fun z : Base => (z,v)) from
      contMDiff_id.prodMk contMDiff_const) using 1
    rw [chartedSpaceSelf_prod]
    rfl
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm («I» := I)).comp hf

/-- The given derivative on the strip is the covariant derivative
in local ambient representatives. -/
def SmoothSection (s : ℝ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace (TotalSpace W V)]
    [FiberBundle W V] [VectorBundle ℝ W V] [ContMDiffVectorBundle ∞ W V I]
    [IsContMDiffRiemannianBundle I ∞ W V] (F : ∀ z, V z) (D : Derivative V) : Prop :=
  ∀ z ∈ strip s, ∃ (O : Set Base) (U : ∀ y, V y) (C : CovariantDerivative I W V),
    IsOpen O ∧ z ∈ O ∧ ContMDiffOn I ((I).prod 𝓘(ℝ,W)) ∞ (T% U) O ∧
    ContMDiffCovariantDerivativeOn W ∞ C.toFun O ∧ C.derivMetricTensor z = 0 ∧
    ∀ q ∈ strip s ∩ O, U q = F q ∧ ∀ v : Base, C U q v = D q v

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace (TotalSpace W V)] [FiberBundle W V] [VectorBundle ℝ W V]
    [ContMDiffVectorBundle ∞ W V I] [IsContMDiffRiemannianBundle I ∞ W V]

local notation "B" => ModelWithCorners.prod I 𝓘(ℝ,W)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

theorem smoothSection_of_global (C : CovariantDerivative I W V) (hs : Current.SmoothConnection C)
    (hm : C.IsMetricCompatible) (hf : ContMDiff I B ∞ (T% F)) (s : ℝ) :
    SmoothSection s W F (fun z => C F z) :=
  fun z _ => ⟨univ,F,C,isOpen_univ,mem_univ _,hf.contMDiffOn,hs _ isOpen_univ,
    congrFun hm z,fun _ _ => ⟨rfl,fun _ => rfl⟩⟩

theorem SmoothSection.pairing (h : SmoothSection s W F D) (hs : 0 < s) : Pairing s F D := by
  constructor
  · intro z hz
    obtain ⟨O,U,C,ho,hm,hu,_,_,he⟩ := h z hz
    have hc : ContDiffOn ℝ ∞ (fun y => ‖U y‖^2) O := by
      simpa only [real_inner_self_eq_norm_sq] using!
        contMDiffOn_iff_contDiffOn.mp (ContMDiffOn.inner_bundle (b := id) (v := U) (w := U) hu hu)
    apply (((hc.contDiffAt (ho.mem_nhds hm)).of_le
      (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffWithinAt).congr_of_eventuallyEq_of_mem _ hz
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)]
      with q hq hq' using congrArg (fun v => ‖v‖^2) (he q ⟨hq,hq'⟩).1.symm
  · intro v w z hz
    obtain ⟨O,U,C,ho,hm,hu,hc,_,he⟩ := h z hz
    have hv (a : Base) := Current.smooth_along C hc hu (direction_smooth a).contMDiffOn
    have hi : ContinuousOn (fun q => ⟪C U q v,C U q w⟫) O :=
      (ContMDiffOn.inner_bundle (E := V) (F := W) (b := id) (v := Current.along (V := V) C (direction v) U)
        (w := Current.along (V := V) C (direction w) U) (hv v) (hv w)).continuousOn
    apply (hi.continuousAt (ho.mem_nhds hm)).continuousWithinAt.congr_of_eventuallyEq_of_mem _ hz
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)]
      with q hq hq'
    rw [(he q ⟨hq,hq'⟩).2,(he q ⟨hq,hq'⟩).2]
  · intro z hz v
    obtain ⟨O,U,C,ho,hm,hu,_,hc,he⟩ := h z hz
    have hd := (hu.contMDiffAt (ho.mem_nhds hm)).mdifferentiableAt (by simp)
    have h₀ := C.derivMetricTensor_apply (σ := U) (τ := U) (X := direction v) z hd hd
    rw [hc,zero_apply,zero_apply,zero_apply] at h₀
    simp only [real_inner_self_eq_norm_sq,real_inner_comm (U z) (C U z _),
      direction,mvfderiv,mfderiv_eq_fderiv] at h₀
    have hf : DifferentiableAt ℝ (fun y => ‖U y‖^2) z := by
      simpa only [real_inner_self_eq_norm_sq] using!
        mdifferentiableAt_iff_differentiableAt.mp
          (MDifferentiableAt.inner_bundle (b := id) (v := U) (w := U) hd hd)
    have hh : (fun y => ‖U y‖^2) =ᶠ[𝓝[strip s] z] fun y => ‖F y‖^2 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)]
        with q hq hq' using congrArg (fun v => ‖v‖^2) (he q ⟨hq,hq'⟩).1
    rw [← hh.fderivWithin_eq_of_mem hz,fderivWithin_eq_fderiv (show UniqueDiffWithinAt ℝ (strip s) z from ClosedData.unique hs z hz) hf,
      ← (he z ⟨hz,hm⟩).1,← (he z ⟨hz,hm⟩).2]
    change 0 = fderiv ℝ (fun y => ‖U y‖^2) z v - ⟪U z,C U z v⟫ - ⟪U z,C U z v⟫ at h₀
    rw [real_inner_comm]
    linarith only [h₀]

end Curvature.Optical.RaySup
