import Curvature.Registration.BallFlow.Interval
import Curvature.Registration.Physical

/-!
# Lifting a curve in expanding coordinate balls

A continuous section is used only on its displayed domain. Local
injectivity is required only on its image. The affine parametrization
of the segment works in both orientations, including a zero-length
segment.

See `st:fd034-2:ball-flow`, `st:registration:graph-domain`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf Model)

def ballDomain (u v : ℝ) (ρ : ℝ → ℝ) : Set Model :=
  {z | z.1 ∈ Icc u v ∧ ‖z.2‖ < ρ z.1}

variable {M : Type*} [TopologicalSpace M] {t : M → ℝ} {Z : M → X}
    {u v : ℝ} {ρ : ℝ → ℝ} {P : Model → M}

/-- The two identities of a section of the clock and spatial coordinates. -/
structure BallSection (t : M → ℝ) (Z : M → X) (P : Model → M)
    (u v : ℝ) (ρ : ℝ → ℝ) : Prop where
  continuous : ContinuousOn P (ballDomain u v ρ)
  section_eq : ∀ s ∈ Icc u v, ∀ x, ‖x‖ < ρ s → (t (P (s,x)),Z (P (s,x))) = (s,x)
  local_inj : ∀ s ∈ Icc u v, ∀ x, ‖x‖ < ρ s →
    ∃ W ∈ 𝓝 (P (s,x)), InjOn (fun p => (t p,Z p)) W

namespace BallSection

variable (B : BallSection t Z P u v ρ)

include B

theorem time {s : ℝ} (hs : s ∈ Icc u v) {x : X} (hx : ‖x‖ < ρ s) :
    t (P (s,x)) = s := congrArg Prod.fst (B.section_eq _ hs _ hx)

theorem space {s : ℝ} (hs : s ∈ Icc u v) {x : X} (hx : ‖x‖ < ρ s) :
    Z (P (s,x)) = x := congrArg Prod.snd (B.section_eq _ hs _ hx)

variable [T2Space M]

theorem lift {q : ℝ → M} {w : ℝ → ℝ} {a : ℝ}
    (hw : ContinuousOn w (Icc 0 a)) (hm : MapsTo w (Icc 0 a) (Icc u v))
    (hq : ContinuousOn q (Icc 0 a)) (hZ : ContinuousOn (Z ∘ q) (Icc 0 a))
    (ht : ∀ r ∈ Icc 0 a, t (q r) = w r)
    (hin : ∀ r ∈ Icc 0 a, ‖Z (q r)‖ < ρ (w r))
    (ha : 0 ≤ a) (he : P (w 0,Z (q 0)) = q 0) :
    ∀ r ∈ Icc 0 a, P (w r,Z (q r)) = q r := by
  let c := fun r => (w r,Z (q r))
  have hc : ContinuousOn c (Icc 0 a) := hw.prodMk hZ
  have hp := B.continuous.comp hc (fun r hr => ⟨hm hr,hin r hr⟩)
  have heq : EqOn (P ∘ c) q (Icc 0 a) := by
    refine inverse_agreement_on (F := fun p => (t p,Z p)) isPreconnected_Icc hp hq
      (fun r hr => ?_) (fun r hr => B.local_inj _ (hm hr) _ (hin r hr))
      ⟨0,left_mem_Icc.mpr ha,he⟩
    exact (B.section_eq _ (hm hr) _ (hin r hr)).trans (Prod.ext (ht r hr).symm rfl)
  exact fun _ hr => heq hr

theorem trajectory {s₀ s₁ L : ℝ} (hs₀ : s₀ ∈ Icc u v) (hs₁ : s₁ ∈ Icc u v)
    {x₀ : X} (hx : ‖x₀‖ < ρ s₀) (hρ : ContinuousOn ρ (Icc u v))
    {q : ℝ → M} {d : ℝ → X} (hc : ContinuousOn q (uIcc s₀ s₁))
    (ht : ∀ s ∈ uIcc s₀ s₁, t (q s) = s) (h₀ : q s₀ = P (s₀,x₀))
    (hd : ∀ s ∈ uIcc s₀ s₁, HasDerivWithinAt (Z ∘ q) (d s) (uIcc s₀ s₁) s)
    (hv : ∀ s ∈ uIcc s₀ s₁, ‖Z (q s)‖ < ρ s → P (s,Z (q s)) = q s → ‖d s‖ ≤ L)
    (hm : ∀ s ∈ uIcc s₀ s₁, ‖x₀‖ + L*|s-s₀| < ρ s) :
    ‖Z (q s₁)‖ < ρ s₁ ∧ P (s₁,Z (q s₁)) = q s₁ ∧
      ‖Z (q s₁) - x₀‖ ≤ L*|s₁-s₀| := by
  let w := fun r : ℝ => s₀ + r * (s₁-s₀)
  let y := q ∘ w
  let x := Z ∘ y
  have hw : Continuous w := by unfold w; fun_prop
  have hw₀ : w 0 = s₀ := by simp [w]
  have hw₁ : w 1 = s₁ := by unfold w; ring
  have hw' : MapsTo w (Icc 0 1) (uIcc s₀ s₁) := by
    rw [← segment_eq_uIcc,segment_eq_image']
    exact fun r hr => ⟨r,hr,rfl⟩
  have hwI := (uIcc_subset_Icc hs₀ hs₁).trans (Subset.rfl : Icc u v ⊆ Icc u v)
  have hi : MapsTo w (Icc 0 1) (Icc u v) := fun _ hr => hwI (hw' hr)
  have hy : ContinuousOn y (Icc 0 1) := hc.comp hw.continuousOn hw'
  have hy₀ : y 0 = P (s₀,x₀) := by rw [show y 0 = q (w 0) from rfl,hw₀,h₀]
  have hx₀ : x 0 = x₀ := by change Z (y 0) = _; rw [hy₀,B.space hs₀ hx]
  have hx' (r) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt x ((s₁-s₀) • d (w r)) (Icc 0 1) r := by
    have H : HasDerivAt w (s₁-s₀) r := by
      simpa [w] using ((hasDerivAt_id' r).mul_const (s₁-s₀)).const_add s₀
    exact (hd _ (hw' hr)).scomp r H.hasDerivWithinAt hw'
  have hcx : ContinuousOn x (Icc 0 1) := fun _ hr => (hx' _ hr).continuousWithinAt
  have hagree (r) (hr : r ∈ Icc (0:ℝ) 1) (hin : ∀ a ∈ Icc 0 r, ‖x a‖ < ρ (w a)) :
      P (w r,x r) = y r := by
    have hsub : Icc (0:ℝ) r ⊆ Icc 0 1 := Icc_subset_Icc_right hr.2
    exact B.lift hw.continuousOn (hi.mono_left hsub) (hy.mono hsub) (hcx.mono hsub)
      (fun _ ha => ht _ (hw' (hsub ha))) hin hr.1
      (show P (w 0,x 0) = y 0 by rw [hw₀,hx₀,hy₀]) _ (right_mem_Icc.mpr hr.1)
  have hbound (r) (hr : r ∈ Icc (0:ℝ) 1) (hin : ∀ a ∈ Icc 0 r, ‖x a‖ < ρ (w a)) :
      ‖(s₁-s₀) • d (w r)‖ ≤ |s₁-s₀| * L := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv _ (hw' hr) (hin _ (right_mem_Icc.mpr hr.1))
      (hagree _ hr hin)) (abs_nonneg _)
  have hmargin (r) (hr : r ∈ Icc (0:ℝ) 1) :
      ‖x 0‖ + |s₁-s₀| * L * r < ρ (w r) := by
    have H : |w r - s₀| = r * |s₁-s₀| := by
      rw [show w r = s₀ + _ from rfl,add_sub_cancel_left,abs_mul,abs_of_nonneg hr.1]
    have HH := hm _ (hw' hr)
    rw [H] at HH
    rw [hx₀]
    linarith
  obtain ⟨hinside,hdisp⟩ := ball_continuation (hρ.comp hw.continuousOn hi) hx' hbound hmargin
  have h₁ := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have H := hagree 1 h₁ hinside
  have he : x 1 = Z (q s₁) := by simp [x,y,hw₁]
  have he' : y 1 = q s₁ := by simp [y,hw₁]
  rw [he,hx₀,mul_comm] at hdisp
  rw [he,he',hw₁] at H
  exact ⟨by simpa only [he,hw₁,Function.comp_apply] using hinside _ h₁,H,hdisp⟩

end BallSection
end Curvature.Registration
