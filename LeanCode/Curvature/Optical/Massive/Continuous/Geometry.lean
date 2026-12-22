import Curvature.Optical.Massive.Data.Blocks
import Curvature.Optical.Massive.Rows.Formula

/-!
# Continuity of the framed differential expressions

Only the frame and the two rotation coefficients enter the gradient
in fixed components. On a singleton interval spatial smoothness is
enough. On the other closed intervals the joint coefficient statement
follows from the smooth family, including both caps.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Massive.ContinuousInverse

open Heat.Parameter (Time)
open Sharp (X)
open Sobolev (Gradient axis)

variable {I : Type*} [TopologicalSpace I] {C₀ h η T : ℝ}

structure Coefficients (P : I → Small C₀ h η) : Prop where
  frame : ∀ i, Continuous (fun z : I × X => (P z.1).e z.2 i)
  rotation : ∀ i, Continuous (fun z : I × X => (P z.1).Γ z.2 i)

namespace Coefficients

theorem family (F : Family C₀ h η T) : Coefficients F.slice :=
  ⟨F.joint.frame,fun i => F.joint.omega (axis i) 1 0⟩

theorem singleton (P : Time 0 → Small C₀ h η) : Coefficients P := by
  let t : Time 0 := ⟨0,le_rfl,le_rfl⟩
  have he (r : Time 0) : P r = P t := congrArg P (Subtype.ext (le_antisymm r.2.2 r.2.1))
  constructor
  · intro i
    simp only [he]
    exact ((P t).regular i).continuous.comp continuous_snd
  · intro i
    simp only [he]
    exact ((P t).toPlane.gamma_regular i).continuous.comp continuous_snd

theorem of_smooth (hT : T ∈ Icc 0 1) (P : Time T → Small C₀ h η)
    (g : ℝ × X → Chart.Form X) (e : ℝ → X → Sharp.Frame.Basis₂)
    (hg : ContDiffOn ℝ ∞ g (Icc 0 T ×ˢ univ))
    (he : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X => e z.1 z.2 i) (Icc 0 T ×ˢ univ))
    (hge : ∀ (t : Time T) x, g (t,x) = (P t).g x)
    (hee : ∀ t : Time T, e t = (P t).e) : Coefficients P := by
  rcases hT.1.eq_or_lt with h₀ | h₀
  · subst T
    exact singleton P
  · exact family (⟨⟨h₀,hT.2⟩,P,g,e,hg,he,hge,hee⟩ : Family C₀ h η T)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] {P : I → Small C₀ h η} (H : Coefficients P) (D : Block W)
    {u : X → W}

include H in
theorem grad (hu : ContDiff ℝ ∞ u) :
    Continuous (fun z : I × X => D.grad (P z.1).toPlane u z.2) := by
  have hc (a : Fin 2) : Continuous (fun z : I × X => D.grad (P z.1).toPlane u z.2 a) := by
    simp only [D.grad_rows]
    refine continuous_finsetSum _ (fun i _ => ?_)
    exact ((PiLp.continuous_apply 2 _ i).comp (H.frame a)).smul
      ((((hu.continuous_fderiv (by simp)).comp continuous_snd).clm_apply
        continuous_const).add
      ((H.rotation i).smul (D.S.continuous.comp (hu.continuous.comp continuous_snd))))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => W)).comp (continuous_pi hc)

include H in
theorem expr (hu : ContDiff ℝ ∞ u) :
    Continuous (fun z : I × X => D.expr (P z.1).toPlane u z.2) :=
  D.A.continuous.comp (H.grad D hu)

omit [TopologicalSpace I] in
theorem grad_zero (Q : Small C₀ h η) {x : X} (hx : x ∉ tsupport u) :
    D.grad Q.toPlane u x = 0 := by
  refine PiLp.ext fun i => ?_
  rw [Block.grad_apply,fderiv_of_notMem_tsupport ℝ hx,zero_apply,
    image_eq_zero_of_notMem_tsupport hx,map_zero,smul_zero,zero_add,PiLp.zero_apply]

omit [TopologicalSpace I] in
theorem expr_zero (Q : Small C₀ h η) {x : X} (hx : x ∉ tsupport u) :
    D.expr Q.toPlane u x = 0 := by
  rw [Block.expr,grad_zero D Q hx,map_zero]

end Coefficients

end Curvature.Optical.Massive.ContinuousInverse
