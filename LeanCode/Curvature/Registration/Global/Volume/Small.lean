import Curvature.Registration.Global.Coarse
import Curvature.Geometry.BallVolume

/-!
# Small physical balls centred inside a terminal patch

For `st:global-maximal:volume`, translate the given harmonic
chart to the new centre. Its metric comparison covers the whole
ball of radius two there. The scaling factors use r/4.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Family
open Harmonic (X volumeMeasure)
open Atlas (coefficients)
open Extension.Classical (Choices Setup)
local notation "S" => 𝓘(ℝ,X)
attribute [local instance] Temporal.Space.leaf_countable

section Translation
variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold S ∞ N]
    {χ : OpenPartialHomeomorph N X}

def translate (χ : OpenPartialHomeomorph N X) (x : X) :=
  χ.transHomeomorph (Homeomorph.subRight x)

theorem translate_atlas (hχ : χ ∈ maximalAtlas S ∞ N) (x : X) :
    translate χ x ∈ maximalAtlas S ∞ N := by
  refine (mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨?_,?_⟩
  · exact (contMDiffOn_of_mem_maximalAtlas hχ).sub_const x
  · have H : ContMDiff S S ∞ (fun z => z+x) := contMDiff_iff_contDiff.mpr (by fun_prop)
    exact (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp H.contMDiffOn (fun _ hz => hz)

omit [IsManifold S ∞ N] in
theorem translate_form (hχ : χ ∈ maximalAtlas S ∞ N) (x z : X)
    (hz : z+x ∈ χ.target) (g : BilinearField S N) (u v : X) :
    coefficients (translate χ x) g z u v = coefficients χ g (z+x) u v := by
  let L : X → X := fun y => y+x
  have hd : HasFDerivAt L (ContinuousLinearMap.id ℝ X) z := (hasFDerivAt_id _).add_const _
  have he : ⇑(translate χ x).symm = χ.symm ∘ L := rfl
  have hm := (contMDiffAt_symm_of_mem_maximalAtlas hχ hz).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z hm hd.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hd.fderiv] at hc
  change g ((translate χ x).symm z) (mfderiv S S (translate χ x).symm z u)
    (mfderiv S S (translate χ x).symm z v) = _
  rw [he,hc]
  rfl

end Translation

private theorem scale_bounds {a : ℝ} (ha : 0 < a) :
    0 < a / √2 ∧ a / √2 ≤ √2*a ∧ a ≤ (a/√2)*2 ∧
    (a/√2) / (√2*a) = 1/2 := by
  have hs : (0:ℝ) < √2 := by positivity
  have he : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ hs,mul_right_comm,← sq,he]
    linarith
  · rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    exact mul_le_mul_of_nonneg_left (by nlinarith : √2 ≤ 2) ha.le
  · field_simp
    linarith

namespace Base
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    {W : StripWindow K v₀} {F : FamilyConstants} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {y : W.Original W.b}

theorem chart_small (hy : y ∈ I.G.inner) :
    y ∈ I.y.source ∧ ∀ z ∈ closedBall (0:X) 2, z + I.y y ∈ ball (0:X) 4 := by
  have h := I.patch_nesting.2.1 (I.patch_nesting.1 hy)
  refine ⟨h.1,fun z hz => mem_ball_zero_iff.mpr ?_⟩
  have h' : ‖I.y y‖ < 1 := mem_ball_zero_iff.mp h.2
  exact (norm_add_le z (I.y y)).trans_lt (by linarith [mem_closedBall_zero_iff.mp hz])

theorem small_ball (hy : y ∈ I.G.inner) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ W.r/4) :
    ENNReal.ofReal ((4*π/3) / 8 * ρ^3) ≤ W.dev.volume W.b
      ((W.dev.space.slab.slice_metric W.b).spatialBall y ρ) := by
  let χ := translate I.y (I.y y)
  let a := W.harmonicScale
  obtain ⟨hm,hM,ha,he⟩ := scale_bounds W.harmonicScale_pos
  obtain ⟨hs,hb⟩ := I.chart_small hy
  have ht : closedBall (0:X) 2 ⊆ χ.target :=
    fun z hz => I.cap.target (ball_subset_closedBall (hb z hz))
  have hz : χ y = 0 := sub_self _
  have hχ := translate_atlas I.cap.matching.smooth (I.y y)
  have hu : ∀ z ∈ ball (0:X) 2, ∀ v, (a/√2)^2 * ‖v‖^2 ≤
      coefficients χ (W.g₀ W.b) z v v ∧
      coefficients χ (W.g₀ W.b) z v v ≤ (√2*a)^2 * ‖v‖^2 := by
    intro z h v
    have H := hb z (ball_subset_closedBall h)
    have hc := I.cap.comparison _ H v
    have hscale : coefficients I.y (firstForm W) (z+I.y y) v v =
        (a^2)⁻¹ * coefficients I.y (W.g₀ W.b) (z+I.y y) v v := rfl
    rw [hscale] at hc
    rw [translate_form I.cap.matching.smooth _ _ (I.cap.target (ball_subset_closedBall H)),
      div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hp : 0 < a^2 := sq_pos_of_pos W.harmonicScale_pos
    exact ⟨by linarith only [(le_inv_mul_iff₀ hp).mp hc.1],
      by linarith only [(inv_mul_le_iff₀ hp).mp hc.2]⟩
  have H := ((W.dev.space.slab.slice_metric W.b).centered_ball_volume hχ hs hz
    (by norm_num) ht hm hM hu hρ (hr.trans ha)).1
  rw [he,show (1/2:ℝ)^3 * (4*π/3) = (4*π/3)/8 by ring] at H
  exact H

end Base
end Curvature.Registration.Family
