import Curvature.Parabolic.SmoothGraph.Time
import Curvature.Parabolic.SmoothGraph.Spatial

/-!
# Lifting each time jet to every spatial order

The order-zero map is a common injective comparison for all
spatial orders. It also commutes with the oriented integrals, so
the increments lift even before differentiability at the higher
order is known.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.SmoothGraph
open CurveIntegral (extend integralCLM)
open Sobolev (Domain Hs)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {hT : 0 < T} {Λ : Set E} {U : Input E T} {f : Args E → H 4}

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def Translated (Λ : Set E) (U : Input E T) : Prop :=
  ∀ p ∈ Λ ×ˢ ball 0 1, ∀ t y, Hs.realRepresentative (U p t) y =
    Hs.realRepresentative (U (p.1,0) t) (y+p.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Translated.rate (hu : Translated Λ U) {V : Input E T}
    (h : Rate hT (Λ ×ˢ ball 0 1) U V) : Translated Λ V := by
  intro p hp t y
  have hp₀ : (p.1,(0 : Domain 2)) ∈ Λ ×ˢ ball 0 1 := ⟨hp.1,mem_ball_self zero_lt_one⟩
  let L := Translation.evaluate (by norm_num : (1:ℝ) < 4)
  have he : L y ∘ extend hT.le (U p) = L (y+p.2) ∘ extend hT.le (U (p.1,0)) :=
    funext fun _ => hu p hp _ _
  have h₁ := (L y).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (h p hp t)
  have h₂ := (L (y+p.2)).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (h _ hp₀ t)
  rw [he] at h₁
  exact (h₁.derivWithin (uniqueDiffOn_Icc hT _ t.property)).symm.trans
    (h₂.derivWithin (uniqueDiffOn_Icc hT _ t.property))

def low (j : ℕ) : H (j:ℝ) →L[ℝ] H 0 := realLower (Nat.cast_nonneg j) 2 ℝ

def base : H 4 →L[ℝ] H 0 := realLower (by norm_num) 2 ℝ

theorem Translated.lift (ht : Translated Λ U) (ho : IsOpen Λ)
    (hu : ContDiffOn ℝ ∞ U (Λ ×ˢ ball 0 1)) (j : ℕ) :
    ∃ V : E × Domain 2 → Curve T (H (j:ℝ)), ContDiffOn ℝ ∞ V (Λ ×ˢ ball 0 1) ∧
      ∀ p ∈ Λ ×ˢ ball 0 1, ∀ t, low j (V p t) = base (U p t) := by
  let k := max 4 j
  have hk : 4 ≤ (k:ℝ) := by exact_mod_cast (show 4 ≤ k from le_max_left _ _)
  have hj : (j:ℝ) ≤ k := Nat.cast_le.mpr (le_max_right _ _)
  obtain ⟨W,hw,he⟩ := lift_order ho hu ht k hk
  let L := realLower hj 2 ℝ
  refine ⟨_,(L.compLeftContinuous ℝ (Icc 0 T)).contDiff.comp_contDiffOn hw,?_⟩
  intro p hp t
  change low j (L (W p t)) = base (U p t)
  unfold L
  rw [← he p hp t,low,base,realLower_trans,realLower_trans]

theorem lifted_rate {A B : Curve T (H 4)} {j : ℕ} {u v : Curve T (H (j:ℝ))}
    (h : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (extend hT.le A) (B t) (Icc 0 T) t)
    (ha : ∀ t, low j (u t) = base (A t)) (hb : ∀ t, low j (v t) = base (B t))
    (t : Icc (0:ℝ) T) : HasDerivWithinAt (extend hT.le u) (v t) (Icc 0 T) t := by
  apply Pointwise.Family.derivative_of_increment (hab := hT)
  intro a b
  apply realLower_injective (Nat.cast_nonneg j)
  change low j (u b-u a) = low j (CurveIntegral.integral hT.le v a b)
  rw [map_sub,ha,ha,← map_sub,CurveIntegral.sub_eq_integral hT.le h,
    CurveIntegral.integral,CurveIntegral.integral,
    ← base.intervalIntegral_comp_comm (CurveIntegral.intervalIntegrable hT.le B a b),
    ← (low j).intervalIntegral_comp_comm (CurveIntegral.intervalIntegrable hT.le v a b)]
  exact intervalIntegral.integral_congr fun _ _ => (hb _).symm

theorem family (h : Primitive hT Λ U f) (ho : IsOpen Λ)
    (hu : ContDiffOn ℝ ∞ U (Λ ×ˢ ball 0 1)) (ht : Translated Λ U)
    (hf : ContDiffOn ℝ ∞ f (region Λ)) :
    ∃ A : Pointwise.Family hT (Λ ×ˢ ball (0 : Domain 2) 1),
      ∀ l p, p ∈ Λ ×ˢ ball 0 1 → ∀ t, low 4 (A.V l 4 p t) = base (timeJet hT U l p t) := by
  have hh := h.time ho hu hf
  have tr (l : ℕ) : Translated Λ (timeJet hT U l) := by
    induction l with
    | zero => exact ht
    | succ l ih => exact ih.rate (hh l).2
  choose V hs hv using fun l j => (tr l).lift ho (hh l).1 j
  refine ⟨⟨ho.prod isOpen_ball,V,hs,?_,?_⟩,fun l => hv l 4⟩
  · intro l i j hij p hp t
    apply realLower_injective (Nat.cast_nonneg i)
    rw [Pointwise.orderMap,realLower_trans]
    exact (hv l j p hp t).trans (hv l i p hp t).symm
  · intro l j p hp t
    exact lifted_rate (hT := hT) ((hh l).2 p hp) (hv l j p hp) (hv (l+1) j p hp) t

end Curvature.Parabolic.SmoothGraph
