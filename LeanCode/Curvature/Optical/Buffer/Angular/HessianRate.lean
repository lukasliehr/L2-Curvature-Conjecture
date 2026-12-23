import Curvature.Optical.Buffer.Angular.First
import Curvature.Optical.Buffer.Angular.HessianSlope
import Curvature.Optical.Buffer.PhaseBound

/-!
# The transport rate of the round Hessian of the phase

Step 3 of `st:fd115-1:normal-derivatives`, pointwise part. Along the rays `𝓗_ab = ∇^σd_ωu(a,b)`
changes at the rate `nb⁻¹G_ab`. Metricity gives
`|∇(nb⁻¹G_ab)| ≤ 4|𝔞|+8|∇b|+4(|∇W_a|+|∇W_b|)` for unit vectors a,b, where `𝔞 = ∇log n` and
`W = d_ωN`. The columns of W on a signed face are smooth up to the caps.
-/

open Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (covE)
open Slab (side)

/-- The size of the three terms of the product rule. -/
private theorem rate_bound {n i γ dγ db dl A₁ A₂ A₃ : ℝ} (hn : 0 ≤ n) (hn₁ : n ≤ 1) (hi : 0 ≤ i)
    (hi₂ : i ≤ 2) (hγ : |γ| ≤ 2) (h₁ : |dγ| ≤ A₁) (h₂ : |db| ≤ A₂) (h₃ : |dl| ≤ A₃) :
    |n * (i * dγ + γ * (-i ^ 2 * db)) + i * γ * (n * dl)| ≤ 2 * A₁ + 8 * A₂ + 4 * A₃ := by
  have hm : n * i ≤ 2 := (mul_le_mul hn₁ hi₂ hi zero_le_one).trans_eq (one_mul _)
  have hm₀ : 0 ≤ n * i := mul_nonneg hn hi
  have k₁ : |n * i * dγ| ≤ 2 * A₁ := by
    rw [abs_mul,abs_of_nonneg hm₀]
    exact mul_le_mul hm h₁ (abs_nonneg _) zero_le_two
  have k₂ : |n * i * γ| ≤ 4 := by
    rw [abs_mul,abs_of_nonneg hm₀]
    exact (mul_le_mul hm hγ (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
  have k₃ : |n * i * γ * (i * db)| ≤ 8 * A₂ := by
    rw [abs_mul,abs_mul i,abs_of_nonneg hi]
    refine (mul_le_mul k₂ (mul_le_mul hi₂ h₂ (abs_nonneg _) zero_le_two)
      (mul_nonneg hi (abs_nonneg _)) (by norm_num)).trans_eq (by ring)
  have k₄ : |n * i * γ * dl| ≤ 4 * A₃ := by
    rw [abs_mul]
    exact mul_le_mul k₂ h₃ (abs_nonneg _) (by norm_num)
  have e : n * (i * dγ + γ * (-i ^ 2 * db)) + i * γ * (n * dl) =
      n * i * dγ + -(n * i * γ * (i * db)) + n * i * γ * dl := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add k₁ ?_)) k₄)
  rwa [abs_neg]

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ)

/-- The rate `nb⁻¹G_ab` at which `(∇^σd_ωu)_ab` changes along the rays. -/
def gramRate (θ : Sphere) (a c : planeAt θ) (q : ℝ × Space) : ℝ :=
  B.slab.n q * ((B.b q θ)⁻¹ * B.G q θ a c)

variable {θ : Sphere} {a c : planeAt θ}
    (ha : SmoothVector (Time.Domain.closedInterval B.pos) fun q => ((0:ℝ),B.dN q θ a))
    (hc : SmoothVector (Time.Domain.closedInterval B.pos) fun q => ((0:ℝ),B.dN q θ c))

theorem gram_metric : (fun q => B.G q θ a c) = fun q =>
    B.slab.metric q ((0:ℝ),B.dN q θ a) ((0:ℝ),B.dN q θ c) := funext fun q => by
  rw [PhaseSlab.metric_slice,mul_zero,zero_add]
  rfl

include ha hc

theorem gram_contDiff : ContDiffOn ℝ ∞ (fun q => B.G q θ a c) (Icc 0 S ×ˢ (univ : Set Space)) := by
  rw [B.gram_metric]
  exact ((metric_contDiff B.slab).clm_apply (vector_contDiff ha)).clm_apply (vector_contDiff hc)

theorem gramRate_contDiff :
    ContDiffOn ℝ ∞ (B.gramRate θ a c) (Icc 0 S ×ˢ (univ : Set Space)) :=
  B.lapse_smooth.smooth.mul (((lapse_contDiff B.phase θ).inv fun _ hq =>
    (B.phase.b_pos hq.1 (mem_univ θ)).ne').mul (B.gram_contDiff ha hc))

/-- The slice differential of the rate for unit vectors a,b. -/
theorem gramRate_diff_le (h₂ : B.Charts 2) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (ha₁ : ‖a‖ = 1)
    (hc₁ : ‖c‖ = 1) (V : Space) :
    |diff (Time.Domain.closedInterval B.pos) (B.gramRate θ a c) p ((0:ℝ),V)| ≤
      (4 * B.slab.length p (B.slab.grad p B.phase.logn) +
        8 * B.slab.length p (B.slab.grad p fun q => B.phase.b q θ) +
        4 * (sliceLength B.slab p ((covE B.slab p fun q => B.dN q θ a).comp (.inr ℝ ℝ Space)) +
          sliceLength B.slab p ((covE B.slab p fun q => B.dN q θ c).comp (.inr ℝ ℝ Space)))) *
            B.slab.length p V := by
  let J := Time.Domain.closedInterval B.pos
  have hq : p ∈ side J.carrier Space := ⟨hp,mem_univ _⟩
  have hu := side_unique J p hq
  have hb₀ : B.phase.b p θ ≠ 0 := (B.phase.b_pos hp (mem_univ θ)).ne'
  obtain ⟨hn,hn₁⟩ := B.lapse p.1 hp p.2
  have hn₀ : 0 < B.slab.n p := lt_of_lt_of_le (by norm_num) hn
  have fn := ((B.lapse_smooth.smooth p hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have fb := ((lapse_contDiff B.phase θ p hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have fG := ((B.gram_contDiff ha hc p hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have fi := (hasDerivAt_inv hb₀).comp_hasFDerivWithinAt p fb
  have hl : ContDiffOn ℝ ∞ B.phase.logn (side J.carrier Space) :=
    B.lapse_smooth.smooth.log fun q hq => by
      have := (B.lapse q.1 hq.1 q.2).1
      exact (lt_of_lt_of_le (by norm_num) this).ne'
  have dn : diff J B.slab.n p ((0:ℝ),V) =
      B.slab.n p * diff J B.phase.logn p ((0:ℝ),V) := by
    have h : diff J B.phase.logn p ((0:ℝ),V) = (B.slab.n p)⁻¹ * diff J B.slab.n p ((0:ℝ),V) :=
      DFunLike.congr_fun ((fn.log hn₀.ne').fderivWithin hu) _
    rw [h,mul_inv_cancel_left₀ hn₀.ne']
  have dr : diff J (B.gramRate θ a c) p ((0:ℝ),V) = B.slab.n p * ((B.phase.b p θ)⁻¹ *
      diff J (fun q => B.G q θ a c) p ((0:ℝ),V) + B.G p θ a c * (-(B.phase.b p θ ^ 2)⁻¹ *
        diff J (fun q => B.phase.b q θ) p ((0:ℝ),V))) + (B.phase.b p θ)⁻¹ * B.G p θ a c *
          diff J B.slab.n p ((0:ℝ),V) :=
    DFunLike.congr_fun ((fn.mul (fi.mul fG)).fderivWithin hu) _
  have dG : diff J (fun q => B.G q θ a c) p ((0:ℝ),V) =
      B.slab.slice p (covE B.slab p (fun q => B.dN q θ a) ((0:ℝ),V)) (B.dN p θ c) +
        B.slab.slice p (B.dN p θ a) (covE B.slab p (fun q => B.dN q θ c) ((0:ℝ),V)) := by
    rw [B.gram_metric]
    refine (B.slab.metric_rule ha hc hp ((0:ℝ),V)).trans ?_
    rw [PhaseSlab.metric_slice,PhaseSlab.metric_slice,covE_snd (D := B.slab) hp,
      covE_snd (D := B.slab) hp,mul_zero,mul_zero,zero_mul,zero_add,zero_add]
  have hV : 0 ≤ B.slab.length p V := Real.sqrt_nonneg _
  have hs (Y : ℝ × Space → Space) : B.slab.length p (covE B.slab p Y ((0:ℝ),V)) ≤
      sliceLength B.slab p ((covE B.slab p Y).comp (.inr ℝ ℝ Space)) * B.slab.length p V :=
    sliceLength_apply (D := B.slab) hp ((covE B.slab p Y).comp (.inr ℝ ℝ Space)) V
  have k₁ : |diff J (fun q => B.G q θ a c) p ((0:ℝ),V)| ≤
      2 * (sliceLength B.slab p ((covE B.slab p fun q => B.dN q θ a).comp (.inr ℝ ℝ Space)) +
        sliceLength B.slab p ((covE B.slab p fun q => B.dN q θ c).comp (.inr ℝ ℝ Space))) *
          B.slab.length p V := by
    rw [dG]
    refine (abs_add_le _ _).trans ((add_le_add
      ((slice_abs_le (D := B.slab) hp _ _).trans (mul_le_mul (hs _) (B.column_length_le h₂ hp hc₁)
        (Real.sqrt_nonneg _) (mul_nonneg (sliceLength_nonneg _) hV)))
      ((slice_abs_le (D := B.slab) hp _ _).trans (mul_le_mul (B.column_length_le h₂ hp ha₁) (hs _)
        (Real.sqrt_nonneg _) zero_le_two))).trans_eq (by ring))
  have k₂ := diff_grad_le (D := B.slab) hp (function_of_contDiff (lapse_contDiff B.phase θ)) V
  have k₃ := diff_grad_le (D := B.slab) hp (function_of_contDiff hl) V
  have hi := B.lapse_half (θ := θ) h₂ hp
  have h := rate_bound hn₀.le hn₁ (inv_pos.mpr hi.1).le hi.2.1
    (h₂.G_norm (t := p.1) hp p.2 θ ha₁ hc₁) k₁ k₂ k₃
  rw [inv_pow] at h
  change |diff J (B.gramRate θ a c) p ((0:ℝ),V)| ≤ _
  rw [dr,dn]
  exact h.trans_eq (by ring)

end BufferSlab

namespace SignedFace

variable {K Λ : ℝ} (F : SignedFace K Λ)

/-- The columns of `W = d_ωN` are smooth up to the caps. -/
theorem column_smooth (e : planeAt F.face.θ) (he : ‖e‖ = 1) :
    SmoothVector (Time.Domain.closedInterval F.B.pos) fun q => ((0:ℝ),F.B.dN q F.face.θ e) :=
  vector_of_contDiff ((F.direction e he).W_contDiff.congr fun _ hq => (F.W_eq e he hq.1).symm)

/-- `|d(nb⁻¹G_ab)(V)| ≤ (4|𝔞|+8|∇b|+4(|∇W_a|+|∇W_b|))|V|` on a signed face. -/
theorem gramRate_le (h₂ : F.B.Charts 2) {a c : planeAt F.face.θ} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
    {p : ℝ × Space} (hp : p.1 ∈ Icc 0 F.S) (V : Space) :
    |diff (Time.Domain.closedInterval F.B.pos) (F.B.gramRate F.face.θ a c) p ((0:ℝ),V)| ≤
      (4 * ordinaryLength F.B.phase F.face.θ .acc p +
        8 * ordinaryLength F.B.phase F.face.θ .gradb p +
          4 * (F.face.slopeA F.B a p + F.face.slopeA F.B c p)) * F.B.slab.length p V :=
  F.B.gramRate_diff_le (F.column_smooth a ha) (F.column_smooth c hc) h₂ hp ha hc V

end SignedFace
end Curvature.Optical.Buffer
