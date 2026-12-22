import Curvature.Initial.Cap.Outer.Rows
import Curvature.Initial.RadialCutoff

/-!
# The cutoff pair of spatial differentials

Lemma `st:fd096-3:outer-integrals`. The two scalar columns are the
trace t and the lapse a. Keep both Cartesian derivative slots ordered
in the first derivative of the pair. The cutoff is constant in the
open ball, and no estimate on the uncut fields there is used.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Sobolev (directional classicalGradient axis)
open Angular (Sphere)
open CapArea (Frame)
open Extension.Classical (classicalPartial)
open Weighted (JetIndex)
open Parabolic.Graph.Coefficient (directional_smooth directional_post)

def ρ (x : X) := radialCutoff r₀ r₁ x

theorem cutoff :
    ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      ∀ x : X, ρ x ∈ Icc (0:ℝ) 1 ∧ (‖x‖ ≤ r₀ → ρ x = 1) ∧ (r₁ ≤ ‖x‖ → ρ x = 0) := by
  obtain ⟨h₁,h₂,_,_,h⟩ := radial_cutoff (V := X) (by norm_num [r₀] : 0 < r₀)
    (by norm_num [r₀,r₁] : r₀ < r₁)
  exact ⟨h₁,h₂,h⟩

theorem cutoff_derivative :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : X, ‖fderiv ℝ ρ x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (cutoff.2.1.fderiv ℝ).exists_bound_of_continuous
    (cutoff.1.fderiv_right (m := ∞) (by simp)).continuous
  exact ⟨max 1 B,le_max_left _ _,fun x => (hB x).trans (le_max_right _ _)⟩

abbrev Columns := Bool × I
abbrev PairArray := EuclideanSpace ℝ Columns

def column : Bool → Tag
  | false => trace
  | true => lapse

def field (f : Pair → Output) (w : Sphere) (a : Tag) (x : X) := f (x,w.val) a

def differentials (f : Pair → Output) (w : Sphere) (x : X) : PairArray :=
  WithLp.toLp 2 fun i => classicalGradient (field f w (column i.1)) x i.2

def cut (f : Pair → Output) (w : Sphere) (x : X) := (1 - ρ x) • differentials f w x

variable {f : Pair → Output} {w : Sphere} (hf : ContDiffOn ℝ ∞ f Ω)

include hf

theorem smooth_field (w : Sphere) (a : Tag) : ContDiff ℝ ∞ (field f w a) :=
  smooth_slice (smooth_component hf a) w

theorem smooth_differentials (w : Sphere) : ContDiff ℝ ∞ (differentials f w) :=
  (contDiff_piLp 2).mpr fun i => ((smooth_field hf w (column i.1)).fderiv_right
    (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_cut (w : Sphere) : ContDiff ℝ ∞ (cut f w) :=
  (contDiff_const.sub cutoff.1).smul (smooth_differentials hf w)

theorem read_space (b : Frame w) (a : Tag) (j : Word) (s : List I) (hs : slots j = spaceList s)
    (x : X) : read b f (a,j) x = directional (s.map axis) (field f w a) x := by
  rw [read_component hf]
  change test b (slots j) (component f a) _ = _
  rw [hs,show spaceList s = spaceList s ++ [] from (List.append_nil _).symm,
    spatial_test (smooth_component hf a)]
  rfl

theorem differential_bound (b : Frame w) (x : X) : ‖differentials f w x‖ ≤ 6 * ‖F b f x‖ := by
  have he (i : Columns) : ‖differentials f w x i‖ ≤ ‖F b f x‖ := by
    have hr : inF (column i.1,some (.inl i.2,none)) = true := by cases i.1 <;> rfl
    have hh := read_le b f hr x
    rw [read_space hf b _ _ [i.2] rfl x] at hh
    exact hh
  simpa [Columns,I] using Parabolic.Interior.Mixed.norm_le _ he

theorem next_bound (b : Frame w) (x : X) (j : I) :
    ‖fderiv ℝ (differentials f w) x (axis j)‖ ≤ 6 * ‖F b f x‖ := by
  have he (i : Columns) : ‖fderiv ℝ (differentials f w) x (axis j) i‖ ≤ ‖F b f x‖ := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) i
    have hd := DFunLike.congr_fun (L.hasFDerivAt.comp x
      ((smooth_differentials hf w).differentiable (by simp) x).hasFDerivAt).fderiv (axis j)
    have hr : inF (column i.1,some (.inl j,some (.inl i.2))) = true := by cases i.1 <;> rfl
    have hh := read_le b f hr x
    rw [read_space hf b _ _ [j,i.2] rfl x] at hh
    exact (congrArg norm hd.symm).trans_le hh
  simpa [Columns,I] using Parabolic.Interior.Mixed.norm_le _ he

theorem cut_value (b : Frame w) (x : X) : ‖cut f w x‖ ≤ 6 * ‖F b f x‖ := by
  rw [cut,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (cutoff.2.2 x).1.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (cutoff.2.2 x).1.1)).trans
    (differential_bound hf b x)

theorem cut_partial {B : ℝ} (hB : ∀ x : X, ‖fderiv ℝ ρ x‖ ≤ B) (b : Frame w) (x : X) (i : I) :
    ‖fderiv ℝ (cut f w) x (axis i)‖ ≤ (6 + 6*B) * ‖F b f x‖ := by
  have h₁ := (cutoff.1.differentiable (by simp) x).hasFDerivAt
  have h₂ := ((smooth_differentials hf w).differentiable (by simp) x).hasFDerivAt
  have hd := ((h₁.const_sub 1).smul h₂).fderiv
  have hh : ‖-(fderiv ℝ ρ x) (axis i)‖ ≤ B := by
    rw [norm_neg]
    exact ((fderiv ℝ ρ x).le_opNorm _).trans (by rw [Sobolev.norm_axis,mul_one]; exact hB x)
  change ‖fderiv ℝ ((fun y => 1 - ρ y) • differentials f w) x (axis i)‖ ≤ _
  rw [hd,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,neg_apply]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (cutoff.2.2 x).1.2)]
  have he := (mul_le_of_le_one_left (norm_nonneg _)
    (sub_le_self (1:ℝ) (cutoff.2.2 x).1.1)).trans (next_bound hf b x i)
  exact (add_le_add he (mul_le_mul hh (differential_bound hf b x) (norm_nonneg _)
    ((norm_nonneg _).trans hh))).trans_eq (by ring)

end Curvature.Initial.Cap.Outer
