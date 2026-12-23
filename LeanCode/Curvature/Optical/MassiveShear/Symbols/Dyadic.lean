import Curvature.Extension.Ball.Comparison
import Curvature.Optical.MassiveShear.Symbols.Family

/-!
# Orders from bounds on dyadic annuli

For `st:fd116-1:coefficients`. The exterior hypotheses are stated on the annuli `R ≤ |x| ≤ 2R` for
large dyadic `R`. The annulus containing `x` has a radius comparable to `⟨x⟩`, so they give decay
in the weight. All derivatives of an order are controlled by the Cartesian partial derivatives of
this order. Arrays which do not depend on the angle form a family with a trivial recursion.
-/

open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Space)
open JetProducts (jet)
open Sharp (X)
open Sobolev (axis directional coordinateDirections)

/-- Bounds on the dyadic annuli give decay in the weight. -/
theorem dyadic_weight {s : ℝ} (hs : 0 ≤ s) {ι : Type*} {a : ι → Space → ℝ}
    (h : ∃ C : ℝ, ∀ᶠ i : ℕ in atTop, ∀ t, ∀ x : Space, 2^i ≤ ‖x‖ → ‖x‖ ≤ 2*2^i →
      a t x ≤ C * ((2:ℝ)^i)^(-s)) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ ∀ t x, ρ ≤ ‖x‖ → a t x ≤ C * weight x ^ (-s) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp hC
  refine ⟨max C 0 * 3^s,2^i₀,by positivity,fun t x hx => ?_⟩
  have h₁ : (1:ℝ) ≤ ‖x‖ := (one_le_pow₀ one_le_two).trans hx
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near h₁ one_lt_two
  have h₂ : i₀ ≤ i := by
    have := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp (hx.trans_lt hi')
    omega
  have h₃ : (1:ℝ) ≤ 2^i := one_le_pow₀ one_le_two
  rw [pow_succ] at hi'
  have h₄ : weight x ≤ 3 * 2^i := (weight_le x).trans (by linarith)
  refine (hi₀ i h₂ t x hi (by linarith)).trans ?_
  have h₅ : ((2:ℝ)^i)^(-s) ≤ 3^s * weight x ^ (-s) := by
    have h₆ : (3 * 2^i : ℝ)^(-s) ≤ weight x ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (weight_pos x) h₄ (neg_nonpos.mpr hs)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h₆
    calc ((2:ℝ)^i)^(-s) = 3^s * (3^(-s) * ((2:ℝ)^i)^(-s)) := by
          rw [← mul_assoc,← Real.rpow_add (by norm_num),add_neg_cancel,Real.rpow_zero,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₆ (by positivity)
  calc C * ((2:ℝ)^i)^(-s) ≤ max C 0 * ((2:ℝ)^i)^(-s) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (3^s * weight x ^ (-s)) := mul_le_mul_of_nonneg_left h₅ (le_max_right _ _)
    _ = _ := (mul_assoc _ _ _).symm

/-- A derivative of order `n` is controlled by the Cartesian partial derivatives of this order. -/
theorem iterated_le_partials {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → F}
    {x : Space} (hf : ContDiffAt ℝ ∞ f x) {n : ℕ} {B : ℝ} (hB : ∀ σ : Fin n → Fin 3,
      ‖directional (coordinateDirections (Weighted.multiplicity σ)) f x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ 3^n * B := by
  refine (Sobolev.opNorm_le_sum_coords _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => B) fun σ _ => ?_).trans_eq (by simp)
  rw [Extension.Ball.string_eq_coordinate σ hf]
  exact hB σ

/-- The derivatives in the interior directions of a function which is smooth up to the ends of a
parameter interval. -/
theorem partial_smooth {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set P}
    {O : Set E} (hA : UniqueDiffOn ℝ A) (hO : IsOpen O) {g : P × E → F}
    (hg : ContDiffOn ℝ ∞ g (A ×ˢ O)) :
    ContDiffOn ℝ ∞ (fun q : P × E => fderiv ℝ (fun e => g (q.1,e)) q.2) (A ×ˢ O) := by
  have h₀ : ContDiffOn ℝ ∞ (fun q => (fderivWithin ℝ g (A ×ˢ O) q).comp (.inr ℝ P E))
      (A ×ˢ O) :=
    (hg.fderivWithin (hA.prod hO.uniqueDiffOn) (by simp)).clm_comp contDiffOn_const
  refine h₀.congr fun q hq => ?_
  have h₁ := ((hg.differentiableOn (by simp)) (q.1,q.2) hq).hasFDerivWithinAt
  have h₂ : HasFDerivWithinAt (fun e => g (q.1,e))
      ((fderivWithin ℝ g (A ×ˢ O) (q.1,q.2)).comp (.inr ℝ P E)) O q.2 :=
    HasFDerivWithinAt.comp (g := g) (f := fun e => (q.1,e)) q.2 h₁
      (hasFDerivAt_prodMk_right q.1 q.2).hasFDerivWithinAt fun e he => ⟨hq.1,he⟩
  exact (h₂.hasFDerivAt (hO.mem_nhds hq.2)).fderiv

/-- An array without angular dependence whose spatial derivatives decay for large `x`. -/
theorem order_spatial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Window} {s : ℝ}
    {A : Set ℝ} (hA : IsCompact A) (hd : UniqueDiffOn ℝ A) {f : ℝ × Space → F}
    (hf : ContDiffOn ℝ ∞ f (A ×ˢ univ))
    (h : ∀ n : ℕ, ∃ C ρ : ℝ, ∀ (t : A) (x : Space), ρ ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ n (fun y => f (t,y)) x‖ ≤ C * weight x ^ (-(s+n))) :
    Order Ω s fun (t : A) q => f (t,q.1) := by
  let c : ℕ → A → Space × X → F := fun j t q => if j = 0 then f (t,q.1) else 0
  have hs (t : A) : ContDiff ℝ ∞ fun y => f (t,y) :=
    contDiffOn_univ.mp (hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun y _ => ⟨t.2,trivial⟩)
  have hc : Family Ω s (fun _ => F) c fun _ _ _ => 0 := by
    refine ⟨fun j t x θ _ => ?_,fun _ _ => contDiffOn_const,fun j t x θ _ i => ?_,
      fun j n => ?_⟩
    · by_cases hj : j = 0
      · simp only [c,hj,if_true]
        exact ((hs t).comp contDiff_fst).contDiffAt
      · simp only [c,hj,if_false]
        exact contDiffAt_const
    · have he : HasFDerivAt (c j t) ((if j = 0 then fderiv ℝ (fun y => f (t,y)) x else 0).comp
          (.fst ℝ Space X)) (x,θ) := by
        by_cases hj : j = 0
        · simp only [c,hj,if_true]
          exact HasFDerivAt.comp (g := fun y => f (t,y)) (f := Prod.fst) (x,θ)
            (((hs t).differentiable (by simp)) x).hasFDerivAt hasFDerivAt_fst
        · simp only [c,hj,if_false,ContinuousLinearMap.zero_comp]
          exact hasFDerivAt_const _ _
      rw [dθ,he.fderiv]
      simp
    · by_cases hj : j = 0
      · obtain ⟨C,ρ,hC⟩ := h n
        refine ⟨C,ρ,fun t x hx θ _ => ?_⟩
        simp only [c,hj,if_true]
        exact hC t x hx
      · refine ⟨0,0,fun t x _ θ _ => ?_⟩
        simp only [c,hj,if_false,zero_mul,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,le_refl]
  refine order_of_far hA hd (g := fun z => f (z.1,z.2.1))
    (hf.comp (contDiffOn_fst.prodMk (contDiff_fst.comp contDiff_snd).contDiffOn)
      fun z hz => ⟨hz.1,trivial⟩) fun m => ?_
  obtain ⟨C,ρ,h₀,hC⟩ := hc.far m 0
  exact ⟨C,ρ,h₀,fun t x hx θ hθ => hC t x hx θ hθ⟩

end Curvature.Optical.MassiveShear
