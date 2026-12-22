import Curvature.Optical.Massive.Slice.Morrey.Estimate

/-!
# Local and global Morrey estimates for the massive inverse

For `st:a16-massive:slice`, first use compact support to obtain a
finite supremum. The quantitative estimate then depends only on the
given coefficient bound, the cutoff derivative bound and the fixed
block. The second version uses the constant cutoff once the global
supremum is known.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Slice.Morrey

open Sharp (X)
open Sobolev (L2Class Hs Gradient axis HasWeakGradient)
open Sharp.PlaneSobolev (C C_pos half_range)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {C₀ h η L : ℝ} {D : Block W} {P : Small C₀ h η}

def cost (C₀ L : ℝ) (D : Block W) :=
  1 + (morreyCost + 1) * ((2*L+9)*C (1/2) + 2*‖D.S‖*C₀)

theorem cost_one (hC₀ : 1 ≤ C₀) (hL : 0 ≤ L) (D : Block W) : 1 ≤ cost C₀ L D := by
  have hm := morreyCost_nonneg
  have he := C_pos half_range
  unfold cost
  exact le_add_of_nonneg_right (by positivity)

private theorem scalar {x y U f g : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ U)
    (hC₀ : 1 ≤ C₀) (hl : 0 ≤ L) (hη : 0 ≤ η)
    (hf : f ≤ C (1/2) * x)
    (hg : g ≤ 2*L*(C (1/2)*x) + 8*(C (1/2)*y) + (2*‖D.S‖*U)*(C₀*η))
    (hm : U ≤ morreyCost * (f+g)) :
    U + (f+g) ≤ cost C₀ L D * (x+y+η*U) := by
  have he := C_pos half_range
  have hh := morreyCost_nonneg
  have ht : 0 ≤ x+y+η*U := by positivity
  let B := (2*L+9)*C (1/2) + 2*‖D.S‖*C₀
  have hv : f+g ≤ B*(x+y+η*U) := by
    refine (add_le_add hf hg).trans ?_
    have ha : 0 ≤ 8*C (1/2)*x := by positivity
    have hb : 0 ≤ (2*L+1)*C (1/2)*y := by positivity
    have hc : 0 ≤ (2*L+9)*C (1/2)*(η*U) := by positivity
    have hd : 0 ≤ 2*‖D.S‖*C₀*(x+y) := by positivity
    unfold B
    linarith only [ha,hb,hc,hd]
  calc
    U + (f+g) ≤ (morreyCost+1)*(f+g) := by rw [add_mul,one_mul]; exact add_le_add hm le_rfl
    _ ≤ (morreyCost+1)*(B*(x+y+η*U)) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ cost C₀ L D*(x+y+η*U) := by
      rw [cost,add_mul 1,one_mul,mul_assoc]
      exact le_add_of_nonneg_left ht

variable [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W]
    {F u : Hs 1 2 W} {G g : L2Class 2 (Gradient 2 W)} {θ : X → ℝ}
    {v : Hs (1/2) 2 (Gradient 2 W)}

theorem estimate (H : GradientEq D P.toPlane F G) (hθ : ContDiff ℝ ∞ θ)
    (hb : ∀ x, |θ x| ≤ 1) (hL : ∀ x, ‖fderiv ℝ θ x‖ ≤ L)
    (hu : ⇑(one u) =ᵐ[volume] fun x => θ x • one F x)
    (hv : ⇑(half v) =ᵐ[volume] fun x => θ x • G x)
    (hg : HasWeakGradient ⊤ (one u) g) (ht : MemLp (one u) ⊤ volume) :
    MemLp (one u) 4 volume ∧ MemLp g 4 volume ∧
    lpNorm (one u) ⊤ volume + (lpNorm (one u) 4 volume + lpNorm g 4 volume) ≤
      cost C₀ L D * (‖F‖ + ‖v‖ + η * lpNorm (one u) ⊤ volume) := by
  obtain ⟨hf,hf'⟩ := cutoff_four hb hu
  obtain ⟨hm,hm'⟩ := quantitative H hθ hL hu hv hg ht
  exact ⟨hf,hm,scalar (norm_nonneg F) (norm_nonneg v) lpNorm_nonneg P.bounds.one
    ((norm_nonneg _).trans (hL 0)) P.bounds.size.1 hf' hm' (sup hf hm hg).2⟩

theorem local_estimate (H : GradientEq D P.toPlane F G) (hθ : ContDiff ℝ ∞ θ)
    (hk : HasCompactSupport θ) (hb : ∀ x, |θ x| ≤ 1) (hL : ∀ x, ‖fderiv ℝ θ x‖ ≤ L)
    (hu : ⇑(one u) =ᵐ[volume] fun x => θ x • one F x)
    (hv : ⇑(half v) =ᵐ[volume] fun x => θ x • G x) :
    ∃ g : L2Class 2 (Gradient 2 W), HasWeakGradient ⊤ (one u) g ∧
      MemLp (one u) ⊤ volume ∧ MemLp g 4 volume ∧
      lpNorm (one u) ⊤ volume + lpNorm g 4 volume ≤
        cost C₀ L D * (‖F‖ + ‖v‖ + η * lpNorm (one u) ⊤ volume) := by
  obtain ⟨g,hg,_⟩ := weak_gradient u
  have hm := preliminary H hθ hk hL hu hv hg
  have ht := (sup (cutoff_four hb hu).1 hm hg).1
  have he := (estimate H hθ hb hL hu hv hg ht).2.2
  exact ⟨g,hg,ht,hm,(add_le_add le_rfl (le_add_of_nonneg_left lpNorm_nonneg)).trans he⟩

theorem global_estimate (H : GradientEq D P.toPlane F G) (ht : MemLp (one F) ⊤ volume)
    (hv : ⇑(half v) =ᵐ[volume] G) :
    ∃ g : L2Class 2 (Gradient 2 W), HasWeakGradient ⊤ (one F) g ∧
      MemLp (one F) 4 volume ∧ MemLp g 4 volume ∧
      lpNorm (one F) ⊤ volume + (lpNorm (one F) 4 volume + lpNorm g 4 volume) ≤
        cost C₀ 0 D * (‖F‖ + ‖v‖ + η * lpNorm (one F) ⊤ volume) := by
  obtain ⟨g,hg,_⟩ := weak_gradient F
  refine ⟨g,hg,estimate H (contDiff_const (c := (1:ℝ))) (fun _ => by simp)
    (fun _ => by simp) ?_ ?_ hg ht⟩
  · exact .of_forall fun _ => (one_smul ℝ _).symm
  · exact hv.trans (.of_forall fun _ => (one_smul ℝ _).symm)

end Curvature.Optical.Massive.Slice.Morrey
