import Curvature.Optical.RayChart.Estimates
import Curvature.Optical.RayVariation.Charts
import Curvature.Optical.RayVariation.Prefix

/-!
# Continuation of the signed phases

Step 3 of Theorem `st:active-optical:ray-chart:quantitative`. On the product of a datum the
signed phases are the phases of the Hamilton equation. The slice charts have comparison
constant 2 on the prefix, so the rays keep a lower bound for the uniform additional time
`c_* = d_*/(2D)` and their transported seeds extend both phases through the cap.
-/

open Filter Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical

open Angular (Sphere Space)
open NormalizedPhase (Product SignedPhase Charts scaled)
open NormalData (Event Family Model Seed Sign Ψ signed slice momentum bilinear Window)

/-- Restriction of a field with local extensions to fewer times. -/
theorem Slab.Smooth.restrict {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I J : Set ℝ} {f : ℝ × E → F} (h : Slab.Smooth I f)
    (hJ : J ⊆ I) : Slab.Smooth J f := fun z hz => by
  obtain ⟨O,g,ho,hO,hg,he⟩ := h z ⟨hJ hz.1,mem_univ _⟩
  exact ⟨O,g,ho,hO,hg,he.filter_mono (nhdsWithin_mono _ (prod_mono hJ Subset.rfl))⟩

namespace NormalData

variable {B : NormalBounds} (D : NormalData B) {τ m : ℝ} {I : Set ℝ} {σ : Sign} {u : Family}

/-- The normal product of the datum over a prefix with `1/2 ≤ n ≤ 2`. -/
def product (hS : B.L ≤ 1) (hτ : 0 < τ) (hL : τ ≤ B.L) (hI : I = Icc 0 τ ∨ I = Ico 0 τ)
    (hn : ∀ t ∈ I, ∀ x, D.n (t,x) ∈ Icc (1/2 : ℝ) 2) : Product τ B.m I :=
  have hw : I ⊆ Icc 0 B.L := Window.subset ⟨τ,hτ,hL,hI⟩
  { time := ⟨hτ,hL.trans hS⟩
    lower := B.lower_pos
    interval := hI
    n := D.n
    g := D.g
    smooth_n := D.smooth_n.restrict hw
    smooth_g := D.smooth_g.restrict hw
    lapse := hn
    symmetric := fun t ht => D.symmetric t (hw ht)
    metric_lower := fun t ht x v => (D.metric t (hw ht) x v).1 }

variable {D}

theorem Phase.restrict (h : D.Phase σ I u) {J : Set ℝ} (hJ : J ⊆ I) (hw : Window B.L J) :
    D.Phase σ J u :=
  ⟨hw,param_mono h.smooth hJ,h.initial,fun t ht x w => (h.equation t (hJ ht) x w).mono hJ⟩

section Product

variable {P : Product τ m I} (hn : P.n = D.n) (hg : P.g = D.g) (hw : Window B.L I)
include hg hw

theorem grad_product {t : ℝ} (ht : t ∈ I) (u : Family) (x : Space) (w : Sphere) :
    D.grad u t x w = P.grad u (t,x) w := by
  have hp : ((t,x) : Event) ∈ P.slab := ⟨ht,mem_univ _⟩
  refine (P.h_invertible hp).injective (ContinuousLinearMap.ext fun v => ?_)
  rw [P.h_symm hp,P.h_form,hg,D.gradient_dual hw ht,Product.grad,P.slope_pair hp]
  rfl

omit hw in
theorem length_product (t : ℝ) (x v : Space) : D.length t x v = P.length (t,x) v := by
  rw [length,Product.length,P.h_form,hg]

include hn

/-- The signed solutions on the product are the phases with nonvanishing differential. -/
theorem signed_iff : SignedPhase P D.a σ u ↔
    D.Phase σ I u ∧ ∀ t ∈ I, ∀ x w, Dx (slice u t) w x ≠ 0 := by
  have hT (t : ℝ) (x : Space) (w : Sphere) : D.Tu I u t x w = P.TU u (t,x) w := by
    rw [Tu,Product.TU,hn]
  have hl {t : ℝ} (ht : t ∈ I) (x : Space) (w : Sphere) :
      0 < P.length (t,x) (P.grad u (t,x) w) ↔ Dx (slice u t) w x ≠ 0 := by
    have hp : ((t,x) : Event) ∈ P.slab := ⟨ht,mem_univ _⟩
    have hd (v : Space) : P.h (t,x) (P.grad u (t,x) w) v = Dx (slice u t) w x v :=
      P.slope_pair hp _ v
    rw [Product.length,Real.sqrt_pos]
    refine ⟨fun h h0 => ?_,fun h => P.h_pos hp _ fun h0 => h (ContinuousLinearMap.ext fun v => ?_)⟩
    · rw [hd,h0] at h
      exact lt_irrefl _ h
    · rw [← hd,h0,map_zero]
  constructor
  · intro h
    refine ⟨D.phase_iff_normal.mpr ⟨hw,h.smooth,funext fun z => h.initial z.1 z.2,
      fun t ht x w => ?_⟩,fun t ht x w => (hl ht x w).mp (h.nonzero (t,x) ⟨ht,mem_univ _⟩ w)⟩
    rw [hT,grad_product hg hw ht,length_product hg]
    exact h.equation (t,x) ⟨ht,mem_univ _⟩ w
  · rintro ⟨h,h0⟩
    obtain ⟨-,hs,hi,he⟩ := D.phase_iff_normal.mp h
    refine ⟨hs,fun p hp θ => (hl hp.1 p.2 θ).mpr (h0 p.1 hp.1 p.2 θ),fun p hp θ => ?_,
      fun x θ => congrFun hi (x,θ)⟩
    have h2 := he p.1 hp.1 p.2 θ
    rwa [hT,grad_product hg hw hp.1,length_product hg] at h2

omit hn hw in
/-- The slice charts of the theorem have comparison constant 2 for the signed phase. -/
theorem comparison_of_charts {η : ℝ} (hη : η ∈ Icc (0:ℝ) (1/1000))
    (h : Charts P (scaled σ u) η) : D.Comparison I u 2 := by
  refine ⟨one_le_two,fun t ht w x v => ?_⟩
  obtain ⟨e,he,-,-,hd⟩ := h.slices w t ht
  have hs : ‖fderiv ℝ e x v‖ = ‖fderiv ℝ (Ψ u t w) x v‖ := by
    have hf : ⇑e = σ.val • Ψ u t w := by
      rw [he]
      exact funext fun x => NormalizedPhase.Ψ_scaled σ u t w x
    have hσ : ‖σ.val‖ = 1 := by
      rcases σ.property with h | h <;> rw [h] <;> norm_num
    rw [hf,fderiv_const_smul_field,Pi.smul_apply,smul_apply,norm_smul,hσ,one_mul]
  have h1 := hd (e x) (fderiv ℝ e x v) (fderiv ℝ e x v)
  rw [inverse_differential,e.symm_apply_apply,NormalizedPhase.roundLabel_self,P.h_form,hg,hs,
    abs_le] at h1
  have h2 : 128 * η * ‖fderiv ℝ (Ψ u t w) x v‖ * ‖fderiv ℝ (Ψ u t w) x v‖ ≤
      1/2 * ‖fderiv ℝ (Ψ u t w) x v‖^2 := by
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (by linarith [hη.2]) (sq_nonneg _)
  constructor <;> nlinarith [h1.1,h1.2,sq_nonneg ‖fderiv ℝ (Ψ u t w) x v‖]

end Product

/-- Step 3. A phase with comparison constant 2 on `[0,τ)` extends by any `δ ≤ c_*` in the window. -/
theorem Phase.continuation (h : D.Phase σ I u) (hτ : 0 < τ) (hI : Ico 0 τ ⊆ I)
    (hC : D.Comparison (Ico 0 τ) u 2) {δ : ℝ} (hδ : δ ∈ Icc 0 (B.increment 2))
    (hL : τ + δ ≤ B.L) : ∃ v : Family, D.Phase σ (Icc 0 (τ+δ)) v ∧
      (∀ t ∈ Icc 0 (τ+δ), ∀ x w, Dx (slice v t) w x ≠ 0) ∧
      ∀ t ∈ I ∩ Icc 0 (τ+δ), ∀ x w, v (t,x,w) = u (t,x,w) := by
  obtain ⟨R⟩ := D.ray_existence σ
  have hr := h.restrict hI ⟨τ,hτ,(le_add_of_nonneg_right hδ.1).trans hL,.inr rfl⟩
  have hl := hr.prefix_variation hτ hC R hδ hL
  obtain ⟨v,hv,-,-,-,hD,-⟩ := phase_charts R (add_pos_of_pos_of_nonneg hτ hδ.1) hL
    (half_pos (B.lowerRate_pos one_le_two)) hl
  exact ⟨v,hv,hD,fun t ht x w => Phase.unique (hu := hv) (ht := ht.2) h ht.1 x w⟩

end NormalData

end Curvature.Optical
