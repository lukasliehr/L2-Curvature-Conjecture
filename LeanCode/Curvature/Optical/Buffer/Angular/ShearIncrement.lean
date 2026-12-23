import Curvature.Optical.Buffer.Angular.SpatialSize
import Curvature.Optical.Buffer.Original

/-!
# Increments of the null second form in the angle

For `st:fd115-1:exterior-shear`. With `A_ω = bH+k` and `χ = -A(Π,Π)` one changes A first and then
one projection at a time, so that `|χ_ω| ≤ Λ‖A_ω‖` and
`|χ_ω-χ_ν| ≤ Λ(‖A_ω-A_ν‖+8|ω-ν|‖A_ν‖)`. The connection coefficients of a metric `g ≥ Λ⁻¹` satisfy
`‖Γ‖ ≤ (3/2)Λ‖∂g‖`.
-/

open Module Set
open scoped ContDiff Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form christoffel christoffel_apply koszul koszul_apply)
open NormalData (momentum)

/-- `‖Γ‖ ≤ (3/2)Λ‖∂g‖` for a metric with `g ≥ Λ⁻¹`. -/
theorem christoffel_norm {g : Space → Form Space} {x : Space} {Λ : ℝ} (hΛ : 0 < Λ)
    (hi : (g x).IsInvertible) (hl : ∀ z, Λ⁻¹ * ‖z‖ ^ 2 ≤ g x z z) :
    ‖christoffel g x‖ ≤ 3/2 * Λ * ‖fderiv ℝ g x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
  have h₁ : g x (christoffel g x u v) = koszul (fderiv ℝ g x) u v := hi.self_apply_inverse _
  set d := fderiv ℝ g x
  set z := christoffel g x u v
  have h₂ : g x z z ≤ 3/2 * ‖d‖ * ‖u‖ * ‖v‖ * ‖z‖ := by
    rw [h₁,koszul_apply]
    have a (p q r : Space) : |d p q r| ≤ ‖d‖ * ‖p‖ * ‖q‖ * ‖r‖ :=
      ((d p q).le_opNorm r).trans (mul_le_mul_of_nonneg_right (d.le_opNorm₂ p q) (norm_nonneg r))
    have b₁ := (abs_le.mp (a u v z)).2
    have b₂ := (abs_le.mp (a v u z)).2
    have b₃ := (abs_le.mp (a z u v)).1
    calc _ ≤ 1/2 * (‖d‖ * ‖u‖ * ‖v‖ * ‖z‖ + ‖d‖ * ‖v‖ * ‖u‖ * ‖z‖ + ‖d‖ * ‖z‖ * ‖u‖ * ‖v‖) := by
          linarith
      _ = _ := by ring
  by_cases h : ‖z‖ = 0
  · rw [h]
    positivity
  · have h₃ : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    have h₄ : Λ⁻¹ * ‖z‖ ≤ 3/2 * ‖d‖ * ‖u‖ * ‖v‖ := le_of_mul_le_mul_right
      ((le_of_eq (by ring)).trans ((hl z).trans h₂)) h₃
    rw [inv_mul_le_iff₀ hΛ] at h₄
    linarith

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ)

/-- `A = bH+k`, the form with `χ(X,Y) = -A(ΠX,ΠY)`. -/
def shearForm (θ : Sphere) (p : ℝ × Space) : Form Space :=
  B.b p θ • spatialHess B.phase θ p + B.slab.k p

variable {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ ν : Sphere)
include ht

theorem chi_shearForm (v w : Space) : (B.phase.jet (t,x) θ).chi ((0:ℝ),v) ((0:ℝ),w) =
    -(B.shearForm θ (t,x) (sliceProj B.phase θ (t,x) v) (sliceProj B.phase θ (t,x) w)) :=
  chi_slice (p := (t,x)) ht B.phase θ v w

/-- Euclidean operator norms of forms cost the factor Λ in the lengths of the slice. -/
theorem form_length (A : Form Space) (v w : Space) :
    |A v w| ≤ Λ * ‖A‖ * (B.slab.length (t,x) v * B.slab.length (t,x) w) := by
  have h₁ := B.norm_le_length ht x v
  have h₂ := B.norm_le_length ht x w
  have h₃ : 0 ≤ B.slab.length (t,x) v := Real.sqrt_nonneg _
  refine (A.le_opNorm₂ v w).trans ?_
  calc ‖A‖ * ‖v‖ * ‖w‖ ≤ ‖A‖ * (√Λ * B.slab.length (t,x) v) * (√Λ * B.slab.length (t,x) w) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)) h₂ (norm_nonneg _) (by positivity)
    _ = √Λ * √Λ * ‖A‖ * (B.slab.length (t,x) v * B.slab.length (t,x) w) := by ring
    _ = _ := by rw [Real.mul_self_sqrt B.Λ_pos.le]

/-- `|χ_ω| ≤ Λ‖A_ω‖`. -/
theorem chi_value (v w : Space) : |(B.phase.jet (t,x) θ).chi ((0:ℝ),v) ((0:ℝ),w)| ≤
    Λ * ‖B.shearForm θ (t,x)‖ * (B.slab.length (t,x) v * B.slab.length (t,x) w) := by
  rw [B.chi_shearForm ht,abs_neg]
  refine (B.form_length ht x _ _ _).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg B.Λ_pos.le (norm_nonneg _)))
  exact mul_le_mul (sliceProj_length (p := (t,x)) ht B.phase θ v)
    (sliceProj_length (p := (t,x)) ht B.phase θ w) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- `|χ_ω-χ_ν| ≤ Λ(‖A_ω-A_ν‖+8|ω-ν|‖A_ν‖)`. -/
theorem chi_increment (hc : B.Charts 2) (v w : Space) :
    |(B.phase.jet (t,x) θ).chi ((0:ℝ),v) ((0:ℝ),w) -
        (B.phase.jet (t,x) ν).chi ((0:ℝ),v) ((0:ℝ),w)| ≤
      Λ * (‖B.shearForm θ (t,x) - B.shearForm ν (t,x)‖ + 8 * ‖(θ:Space) - ν‖ *
        ‖B.shearForm ν (t,x)‖) * (B.slab.length (t,x) v * B.slab.length (t,x) w) := by
  have hΛ := B.Λ_pos.le
  have hl (y : Space) : 0 ≤ B.slab.length (t,x) y := Real.sqrt_nonneg _
  have hN : B.slab.length (t,x) (PhaseSlab.normal B.phase (t,x) θ -
      PhaseSlab.normal B.phase (t,x) ν) ≤ 2 * ‖(θ:Space) - ν‖ := hc.chord t ht x θ ν
  rw [B.chi_shearForm ht,B.chi_shearForm ht]
  set A := B.shearForm θ (t,x)
  set A' := B.shearForm ν (t,x)
  set d := ‖(θ:Space) - ν‖
  have hd : 0 ≤ d := norm_nonneg _
  have p₁ (y : Space) := sliceProj_length (p := (t,x)) ht B.phase θ y
  have p₂ (y : Space) := sliceProj_length (p := (t,x)) ht B.phase ν y
  have p₃ (y : Space) : B.slab.length (t,x) (sliceProj B.phase θ (t,x) y -
      sliceProj B.phase ν (t,x) y) ≤ 4 * d * B.slab.length (t,x) y := by
    refine (sliceProj_increment (p := (t,x)) ht B.phase θ ν y).trans ?_
    have := mul_le_mul_of_nonneg_left hN (hl y)
    linarith
  set V := sliceProj B.phase θ (t,x) v
  set W := sliceProj B.phase θ (t,x) w
  set V' := sliceProj B.phase ν (t,x) v
  set W' := sliceProj B.phase ν (t,x) w
  set a := B.slab.length (t,x) v
  set c := B.slab.length (t,x) w
  have ha : 0 ≤ a := hl v
  have hc' : 0 ≤ c := hl w
  have e : -(A V W) - -(A' V' W') = -((A - A') V W + A' (V - V') W + A' V' (W - W')) := by
    simp only [sub_apply,map_sub]
    ring
  have q₁ : |(A - A') V W| ≤ Λ * ‖A - A'‖ * (a * c) := (B.form_length ht x _ _ _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (p₁ v) (p₁ w) (hl _) ha)
      (mul_nonneg hΛ (norm_nonneg _)))
  have q₂ : |A' (V - V') W| ≤ Λ * ‖A'‖ * (4 * d * a * c) := (B.form_length ht x _ _ _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (p₃ v) (p₁ w) (hl _) (by positivity))
      (mul_nonneg hΛ (norm_nonneg _)))
  have q₃ : |A' V' (W - W')| ≤ Λ * ‖A'‖ * (a * (4 * d * c)) := (B.form_length ht x _ _ _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (p₂ v) (p₃ w) (hl _) ha)
      (mul_nonneg hΛ (norm_nonneg _)))
  rw [e,abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  calc _ ≤ Λ * ‖A - A'‖ * (a * c) + Λ * ‖A'‖ * (4 * d * a * c) +
        Λ * ‖A'‖ * (a * (4 * d * c)) := add_le_add (add_le_add q₁ q₂) q₃
    _ = _ := by ring

end BufferSlab
end Curvature.Optical.Buffer
