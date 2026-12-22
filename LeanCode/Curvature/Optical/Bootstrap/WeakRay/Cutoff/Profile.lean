import Curvature.Optical.Estimates.Cutoff
import Curvature.Sharp.Setting.Basic
import Curvature.Sobolev.ThreeSmooth

/-!
# Translated profiles for the weighted ray estimate

For `st:fd112-2:weak-ray` the bump and each of its two first
derivatives have a common bound in L∞, with gradients in L∞ and
L². Translation leaves all three bounds unchanged.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay

open Sharp (X)
open Sobolev (classicalGradient classicalGradient_memLp classicalGradient_continuous
  classicalGradient_compact axis)

structure Profile (m : X → ℝ) (K : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ m
  value : ∀ y, ‖m y‖ ≤ K
  derivative : ∀ y, ‖classicalGradient m y‖ ≤ K
  bulk : eLpNorm (classicalGradient m) 2 volume ≤ ENNReal.ofReal K

namespace Profile

variable {m : X → ℝ} {K L : ℝ}

theorem mono (h : Profile m K) (hle : K ≤ L) : Profile m L :=
  ⟨h.smooth,fun y => (h.value y).trans hle,fun y => (h.derivative y).trans hle,
    h.bulk.trans (ENNReal.ofReal_le_ofReal hle)⟩

theorem of_compact (hm : ContDiff ℝ ∞ m) (hk : HasCompactSupport m) :
    ∃ K : ℝ, 1 ≤ K ∧ Profile m K := by
  have hc : ContDiff ℝ 1 m := hm.of_le (by simp)
  have hg := classicalGradient_memLp hc hk 2
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hm.continuous
  obtain ⟨D,hD⟩ := (classicalGradient_compact hk).exists_bound_of_continuous
    (classicalGradient_continuous hc)
  let K := max (max 1 B) (max D (eLpNorm (classicalGradient m) 2 volume).toReal)
  exact ⟨K,le_max_of_le_left (le_max_left _ _),hm,
    fun x => (hB x).trans (le_max_of_le_left (le_max_right _ _)),
    fun x => (hD x).trans (le_max_of_le_right (le_max_left _ _)),
    (ENNReal.ofReal_toReal hg.2.ne).symm.trans_le
      (ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_right _ _)))⟩

theorem translate (h : Profile m K) (x : X) : Profile (fun y => m (y-x)) K := by
  have he : classicalGradient (fun y => m (y-x)) = classicalGradient m ∘ (fun y => y-x) := by
    funext y
    refine PiLp.ext fun i => ?_
    exact DFunLike.congr_fun (fderiv_comp_sub (f := m) x) (axis i)
  refine ⟨h.smooth.comp (contDiff_id.sub contDiff_const),fun y => h.value (y-x),?_,?_⟩
  · rw [he]
    exact fun y => h.derivative (y-x)
  have hm := classicalGradient_continuous (h.smooth.of_le (by simp))
  rw [he,eLpNorm_comp_measurePreserving hm.aestronglyMeasurable
    (measurePreserving_sub_right volume x)]
  exact h.bulk

theorem translated :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : X, ∃ θ : X → ℝ,
      ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ θ x = 1 ∧
      (∀ y, θ y ∈ Icc 0 1) ∧ Profile θ K ∧
      ∀ i : Fin 2, Profile (fun y => fderiv ℝ θ y (axis i)) K := by
  obtain ⟨χ,hχ,hk,_,hv,_⟩ := dilated_cutoff 2
  obtain ⟨K,hK,hm⟩ := of_compact hχ hk
  let d (i : Fin 2) (y : X) := fderiv ℝ χ y (axis i)
  have hd (i : Fin 2) : ∃ B : ℝ, 1 ≤ B ∧ Profile (d i) B := by
    apply of_compact ((hχ.fderiv_right (by simp)).clm_apply contDiff_const)
    exact (hk.fderiv ℝ).comp_left (g := fun D : X →L[ℝ] ℝ => D (axis i)) rfl
  choose b _ hb using hd
  obtain ⟨B,hB⟩ := (finite_range b).bddAbove
  refine ⟨max K B,le_max_of_le_left hK,fun x => ?_⟩
  let θ (y : X) := χ (y-x)
  have ht := (hm.translate x).mono (le_max_left K B)
  refine ⟨θ,ht.smooth,?_,?_,fun y => (hv (y-x)).1,ht,fun i => ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall x 2) fun y hy => (hv (y-x)).2.2 ?_
    rw [← dist_eq_norm]
    exact (lt_of_not_ge (show ¬dist y x ≤ 2 from hy)).le
  · exact (hv (x-x)).2.1 (by simp)
  have he : (fun y => fderiv ℝ θ y (axis i)) = fun y => d i (y-x) :=
    funext fun _ => DFunLike.congr_fun (fderiv_comp_sub (f := χ) x) _
  rw [he]
  exact ((hb i).translate x).mono (le_max_of_le_right (hB (mem_range_self i)))

end Profile
end Curvature.Optical.Bootstrap.WeakRay
