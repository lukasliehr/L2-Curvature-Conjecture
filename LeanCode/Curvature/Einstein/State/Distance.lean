import Curvature.Einstein.State.Difference
import Curvature.Einstein.State.Normalized

/-!
# Contraction estimate before choosing the common time

Lemma 27.36, first step. The difference of the two frozen solutions
is driven by the previous difference. Both time directions use the
same constants, and the zero initial state removes the initial energy.

See `st:fd029-3:iteration-bounds`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

open Reduction (E State)

variable {T t σ : ℝ} {K L : Region} {G G' : Field E} {V V' Y Y' : Field State}

def DistanceEstimate (L : Region) (M b : ℝ) : Prop :=
  ∀ {K : Region} {T : ℝ} {G G' : Field E} {V V' Y Y' : Field State},
    SmoothPath K L T G V → SmoothPath K L T G' V' → G 0 = G' 0 →
    Curve (Icc (-T) T) ⊤ Y → Curve (Icc (-T) T) ⊤ Y' → Y 0 = Y' 0 →
    Solves T G V Y → Solves T G' V' Y' →
    (∀ t ∈ Icc (-T) T, size 2 (V t) ≤ M) → (∀ t ∈ Icc (-T) T, size 2 (V' t) ≤ M) →
    (∀ t ∈ Icc (-T) T, size 2 (Y t) ≤ M) → (∀ t ∈ Icc (-T) T, size 2 (Y' t) ≤ M) →
    pathSize (Icc (-T) T) 0 (Y-Y') ≤ T * b *
      (pathSize (Icc (-T) T) 0 (Y-Y') + pathSize (Icc (-T) T) 0 (V-V'))

private theorem path_signed {u : Field State} {B : ℝ} (hT : 0 < T)
    (h : ∀ σ : ℝ, σ = -1 ∨ σ = 1 → ∀ t ∈ Icc 0 T, size 0 (u (σ*t)) ≤ B) :
    pathSize (Icc (-T) T) 0 u ≤ B := by
  apply pathSize_le (nonempty_Icc.mpr (neg_le_self hT.le))
  intro t ht
  rcases le_total t 0 with ht'|ht'
  · simpa only [neg_one_mul,neg_neg] using h (-1) (.inl rfl) (-t) ⟨neg_nonneg.mpr ht',neg_le.mp ht.1⟩
  · simpa using h 1 (.inr rfl) t ⟨ht',ht.2⟩

namespace SmoothPath
variable (h : SmoothPath K L T G V) (h' : SmoothPath K L T G' V')
    (hy : Curve (Icc (-T) T) ⊤ Y) (hy' : Curve (Icc (-T) T) ⊤ Y')
    (he : Solves T G V Y) (he' : Solves T G' V' Y')

include h h' hy' in
theorem difference_curve :
    Curve (Icc (-T) T) ⊤ (fun s x => Reduction.A₀ (G s x) (difference G G' V V' Y' s x)) := by
  rw [difference_rhs]
  exact ((h.toStatePath.rhs_curve h.smooth hy').sub
    (h'.toStatePath.rhs_curve h'.smooth hy')).clm_apply
    (((h.toStatePath.boundedJets h.smooth).reduced h.values).1)

include h hy hy' he he' in
theorem difference_equation (ht : t ∈ Icc (-T) T) (x : Domain) :
    Reduction.A₀ (G t x) (derivWithin (fun s => (Y-Y') s x) (Icc (-T) T) t) +
      (∑ j, Reduction.A (G t x) j (spatial (Y-Y') j t x)) =
        Reduction.A₀ (G t x) (difference G G' V V' Y' t x) := by
  have H := (he t ht x).sub (he' t ht x)
  have heq : derivWithin (fun s => (Y-Y') s x) (Icc (-T) T) t = _ :=
    H.derivWithin (uniqueDiffOn_Icc (by linarith [h.time]) t ht)
  rw [heq]
  exact symmetric_difference G' V V' (Reduction.mem_domain (h.values _ ht x))
    ((hy.smooth ht).differentiable (by simp) x) ((hy'.smooth ht).differentiable (by simp) x)

end SmoothPath

theorem distance_estimate (L : Region) {M : ℝ} (hM : 1 ≤ M) :
    ∃ b : ℝ, 1 ≤ b ∧ DistanceEstimate L M b := by
  obtain ⟨C,hC,hc⟩ := difference_bound L hM
  let c := Energy.cost L M
  have hc0 : 0 ≤ c := Energy.cost_nonneg L M
  let b := max 1 (L.timeLower⁻¹ * (c+C))
  refine ⟨b,le_max_left _ _,?_⟩
  intro K T G G' V V' Y Y' h h' hG hy hy' h₀ he he' hv hv' _ hy₂
  let I := Icc (-T) T
  let Z := Y-Y'
  let W := V-V'
  let F := fun s x => Reduction.A₀ (G s x) (difference G G' V V' Y' s x)
  have hz : Curve I ⊤ Z := hy.sub hy'
  have hw : Curve I ⊤ W := h.smooth.sub h'.smooth
  have hf : L2Path I 0 F := ((h.difference_curve h' hy').of_le bot_le).l2
  have hzero : size 0 (Z 0) = 0 := by
    rw [← hz.familySize_single h.zero_mem,familySize_single,show Z 0 = 0 by simp [Z,h₀]]
    simp
  let A := pathSize I 0 Z
  let B := pathSize I 0 W
  have ha : 0 ≤ A := pathSize_nonneg ⟨0,h.zero_mem⟩ 0 Z
  have hb : 0 ≤ B := pathSize_nonneg ⟨0,h.zero_mem⟩ 0 W
  have hC' : 0 ≤ C := zero_le_one.trans hC
  refine path_signed h.time fun σ hσ t ht => ?_
  have H := h.energy_single M hv Z F hz hf (fun _ hr => h.difference_equation hy hy' he he' hr)
    hσ ht
  rw [hzero,mul_zero,zero_add] at H
  let f := fun s => c * size 0 (Z (σ*s)) + (eLpNorm (F (σ*s)) 2 volume).toReal
  have hbound (s : ℝ) (hs : s ∈ uIoc (0:ℝ) t) : ‖f s‖ ≤ (c+C)*(A+B) := by
    rw [uIoc_of_le ht.1] at hs
    have hm := Energy.maps hσ (show s ∈ Icc 0 T from ⟨hs.1.le,hs.2.trans ht.2⟩)
    have h₁ : size 0 (Z (σ*s)) ≤ A := hz.size_le_pathSize isCompact_Icc 0 hm
    have h₂ : size 0 (W (σ*s)) ≤ B := hw.size_le_pathSize isCompact_Icc 0 hm
    have h₃ : (eLpNorm (F (σ*s)) 2 volume).toReal ≤ C * size 0 (W (σ*s)) :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC' (size_nonneg _ _))
        (hc h h' hG hy' _ hm (hv _ hm) (hv' _ hm) (hy₂ _ hm))
    unfold f
    rw [Real.norm_of_nonneg
      (add_nonneg (mul_nonneg hc0 (size_nonneg _ _)) ENNReal.toReal_nonneg)]
    nlinarith only [h₃,mul_le_mul_of_nonneg_left h₁ hc0,mul_le_mul_of_nonneg_left h₂ hC',
      mul_nonneg hc0 hb,mul_nonneg hC' ha]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) hbound
  rw [sub_zero,abs_of_nonneg ht.1] at hi
  refine H.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi)
    (inv_nonneg.mpr L.timeLower_pos.le)).trans ?_)
  change L.timeLower⁻¹ * ((c+C)*(A+B)*t) ≤ T * b * (A+B)
  rw [show L.timeLower⁻¹ * ((c+C)*(A+B)*t) = t * (L.timeLower⁻¹ * (c+C)) * (A+B) by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul ht.2 (le_max_right _ _) (mul_nonneg (inv_nonneg.mpr L.timeLower_pos.le)
      (add_nonneg hc0 hC')) h.time.le) (add_nonneg ha hb)

end Curvature.Einstein.Iteration
