import Curvature.ProductSlab.FixedConnection.Split
import Curvature.ProductSlab.Sources.LapseInputs

/-!
# Leaf estimates for the quadratic arrays of the connection

For Corollary `st:improve2B:fixed:connection`. On one leaf let the null forms of the second
derivatives of the potential be bounded in the gradient dual by numbers with the sum h, and let the
norms of `A, dA, dB, d²B` and `dE` be bounded. Then every entry of the two quadratic arrays of A is
bounded by `243h` and a cubic error. The norm of `E` in `L⁷` lies between those in `L⁶` and `L^∞`.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Initial (RowHolder.extended)
open Recovery.ArrayDual
open Wave (Point)
open Wave.Normal
open WeylArray (epsilon)

variable {S : ℝ} {P : Product S} {A B : Point 3 → Entries} {t : ℝ} (ht : t ∈ Icc 0 S)

include ht

section Main

variable (hB : ContDiffOn ℝ ∞ B (strip 0 S)) {H : Fin 3 × Fin 3 × Slot → Fin 3 × Fin 3 × Slot → ℝ}
    (h₀ : ∀ u w, 0 ≤ H u w) (hH : ∀ u w i j, dualNorm (fun x => P.leaf (t,x))
      (fun x => P.curlForm B u w i j (t,x)) ≤ ENNReal.ofReal (H u w))

include hB h₀ hH

/-- The null forms of the curl are bounded by 81 times the sum of the majorants. -/
theorem main_dual (b b' : Fin 3 × Slot) (i j : Fin 3) :
    dualNorm (fun x => P.leaf (t,x)) (fun x => P.mainForm B b b' i j (t,x)) ≤
      ENNReal.ofReal (81 * ∑ u, ∑ w, H u w) := by
  have hc (u w : Fin 3 × Fin 3 × Slot) (c : ℝ) :
      Continuous fun x : Space => c * P.curlForm B u w i j (t,x) :=
    (slice_continuous (Product.curlForm_continuous hB i j u w) ht).const_mul c
  have h₁ (u w : Fin 3 × Fin 3 × Slot) {c : ℝ} (h : |c| ≤ 1) :
      dualNorm (fun x => P.leaf (t,x)) (fun x => c * P.curlForm B u w i j (t,x)) ≤
        ENNReal.ofReal (∑ u, ∑ w, H u w) := by
    refine (dualNorm_smul _ c fun x => P.curlForm B u w i j (t,x)).trans_le ?_
    refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr h)).trans ((hH u w i j).trans
      (ENNReal.ofReal_le_ofReal ?_))
    exact (Finset.single_le_sum (fun w _ => h₀ u w) (Finset.mem_univ w)).trans
      (Finset.single_le_sum (f := fun u => ∑ w, H u w)
        (fun u _ => Finset.sum_nonneg fun w _ => h₀ u w) (Finset.mem_univ u))
  have hε (u w : Fin 3 × Fin 3) :
      |epsilon b.1 u.1 u.2 * epsilon b'.1 w.1 w.2| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (alternating_abs _ _ _) (abs_nonneg _) (alternating_abs _ _ _)
  have h₂ : dualNorm (fun x => P.leaf (t,x)) (fun x => P.mainForm B b b' i j (t,x)) ≤
      ∑ _u : Fin 3 × Fin 3, ∑ _w : Fin 3 × Fin 3, ENNReal.ofReal (∑ u, ∑ w, H u w) := by
    refine (dualNorm_sum_le (P.leafMetric ht) Finset.univ (Z := fun (u : Fin 3 × Fin 3) x =>
      ∑ w : Fin 3 × Fin 3, epsilon b.1 u.1 u.2 * epsilon b'.1 w.1 w.2 *
        P.curlForm B (u.1,u.2,b.2) (w.1,w.2,b'.2) i j (t,x))
      fun u => continuous_finsetSum _ fun w _ => hc _ _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    exact (dualNorm_sum_le (P.leafMetric ht) Finset.univ fun w => hc _ _ _).trans
      (Finset.sum_le_sum fun w _ => h₁ _ _ (hε u w))
  refine h₂.trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,ENNReal.ofReal_ofNat]
  norm_num

variable (hA : P.Connection A) {ψ : Partition} {K : ℝ} (hE : P.Estimates ψ A K) {e : ℝ}
    (he : eLpNorm (fun x => P.firstWeight A B (t,x)) 3 (P.μ t) *
      eLpNorm (fun x => P.secondWeight A B (t,x)) 2 (P.μ t) * ENNReal.ofReal K ≤ ENNReal.ofReal e)

include hA hE he

omit h₀ hH in
theorem error_dual {G : Space → ℝ} (hG : Continuous G) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, |G x| ≤ c * (P.firstWeight A B (t,x) * P.secondWeight A B (t,x))) :
    dualNorm (fun x => P.leaf (t,x)) G ≤ ENNReal.ofReal (c * e) := by
  obtain ⟨w₁,w₂⟩ := Product.weights_continuous hA hB
  refine (dual_le_of_product ht hE hG (slice_continuous w₁ ht) (slice_continuous w₂ ht) hc
    h).trans ?_
  rw [mul_assoc,ENNReal.ofReal_mul hc]
  exact mul_le_mul_right he _

/-- The entries of the null forms of A. -/
theorem null_dual (h₁ : 0 ≤ e) (a : (Fin 3 × Fin 3) × (Fin 3 × Slot) × (Fin 3 × Slot)) :
    dualNorm (fun x => P.leaf (t,x)) (fun x => P.nullArray A a (t,x)) ≤
      ENNReal.ofReal (243 * ∑ u, ∑ w, H u w + 66 * e) := by
  have hm := slice_continuous (Product.mainForm_continuous (P := P) hB a.2.1 a.2.2 a.1.1 a.1.2) ht
  have hn := slice_continuous ((Product.quadratic_continuous (P := P) hA.smooth).1 a) ht
  have hs : (fun x : Space => P.nullArray A a (t,x)) = fun x =>
      P.mainForm B a.2.1 a.2.2 a.1.1 a.1.2 (t,x) +
        (P.nullArray A a (t,x) - P.mainForm B a.2.1 a.2.2 a.1.1 a.1.2 (t,x)) :=
    funext fun x => (add_sub_cancel _ _).symm
  have hH₀ : 0 ≤ ∑ u, ∑ w, H u w := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => h₀ u w
  rw [hs]
  refine (dualNorm_add_le (P.leafMetric ht) hm (hn.sub hm)).trans ((add_le_add
    (main_dual ht hB h₀ hH _ _ _ _) (error_dual ht hB hA hE he (hn.sub hm) (by norm_num)
      fun x => Product.null_error hA hB a.2.1 a.2.2 a.1.1 a.1.2 ⟨ht,mem_univ x⟩)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The entries of the contracted products of A. -/
theorem cross_dual (h₁ : 0 ≤ e) (a : (Fin 3 × Fin 3) × Slot × Slot) :
    dualNorm (fun x => P.leaf (t,x)) (fun x => P.crossArray A a (t,x)) ≤
      ENNReal.ofReal (243 * ∑ u, ∑ w, H u w + 66 * e) := by
  have hm (l : Fin 3) := slice_continuous
    (Product.mainForm_continuous (P := P) hB (l,a.2.1) (a.1.2,a.2.2) a.1.1 l) ht
  have hn := slice_continuous ((Product.quadratic_continuous (P := P) hA.smooth).2 a) ht
  have hm' : Continuous fun x : Space =>
      ∑ l, P.mainForm B (l,a.2.1) (a.1.2,a.2.2) a.1.1 l (t,x) :=
    continuous_finsetSum _ fun l _ => hm l
  have hs : (fun x : Space => P.crossArray A a (t,x)) = fun x =>
      ∑ l, P.mainForm B (l,a.2.1) (a.1.2,a.2.2) a.1.1 l (t,x) +
        (P.crossArray A a (t,x) - ∑ l, P.mainForm B (l,a.2.1) (a.1.2,a.2.2) a.1.1 l (t,x)) :=
    funext fun x => (add_sub_cancel _ _).symm
  have hH₀ : 0 ≤ ∑ u, ∑ w, H u w := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => h₀ u w
  have h₂ : dualNorm (fun x => P.leaf (t,x)) (fun x : Space =>
      ∑ l, P.mainForm B (l,a.2.1) (a.1.2,a.2.2) a.1.1 l (t,x)) ≤
        ENNReal.ofReal (243 * ∑ u, ∑ w, H u w) := by
    refine (dualNorm_sum_le (P.leafMetric ht) Finset.univ hm).trans ((Finset.sum_le_sum fun l _ =>
      main_dual ht hB h₀ hH _ _ _ _).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_nsmul]
    refine congrArg _ ?_
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [hs]
  refine (dualNorm_add_le (P.leafMetric ht) hm' (hn.sub hm')).trans ((add_le_add h₂
    (error_dual ht hB hA hE he (hn.sub hm') (by norm_num)
      fun x => Product.cross_error hA hB ⟨ht,mem_univ x⟩ a)).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end Main

section Weights

variable (hA : P.Connection A) (hB : ContDiffOn ℝ ∞ B (strip 0 S))

include hA hB

/-- The norms of the weights on a leaf. -/
theorem weight_norms : eLpNorm (fun x => P.firstWeight A B (t,x)) 3 (P.μ t) ≤
      P.sliceNorm 3 (P.grad fun q => A q - P.curl B q) t +
        P.sliceNorm 6 A t * P.sliceNorm 6 (P.grad B) t ∧
    eLpNorm (fun x => P.secondWeight A B (t,x)) 2 (P.μ t) ≤
      P.sliceNorm 2 (P.grad A) t + P.sliceNorm 2 (P.grad₂ B) t := by
  have c₁ := slice_continuous
    (P.grad_smooth (hA.smooth.sub (Product.curl_smooth (P := P) hB))).continuousOn ht
  have c₂ := slice_continuous hA.smooth.continuousOn ht
  have c₃ := slice_continuous (P.grad_smooth hB).continuousOn ht
  have c₄ := slice_continuous (P.grad_smooth hA.smooth).continuousOn ht
  have c₅ := slice_continuous (P.grad₂_smooth hB).continuousOn ht
  constructor
  · refine (eLpNorm_add_le (f := fun x => ‖P.grad (fun q => A q - P.curl B q) (t,x)‖)
      (g := fun x => ‖A (t,x)‖ * ‖P.grad B (t,x)‖) c₁.norm.aestronglyMeasurable
        (c₂.norm.mul c₃.norm).aestronglyMeasurable (by norm_num)).trans
          (add_le_add (eLpNorm_norm _).le ?_)
    refine RowHolder.extended ?_ c₂.aestronglyMeasurable c₃.aestronglyMeasurable
      (.of_forall fun x => ?_)
    · rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
    · rw [norm_mul,norm_norm,norm_norm]
  · exact (eLpNorm_add_le (f := fun x => ‖P.grad A (t,x)‖) (g := fun x => ‖P.grad₂ B (t,x)‖)
      c₄.norm.aestronglyMeasurable c₅.norm.aestronglyMeasurable (by norm_num)).trans
        (add_le_add (eLpNorm_norm _).le (eLpNorm_norm _).le)

end Weights

/-- The norm in `L⁷` on a leaf is at most the larger one of those in `L⁶` and `L^∞`. -/
theorem slice_seven {W : Type*} [NormedAddCommGroup W] {f : Point 3 → W}
    (hf : ContinuousOn f (strip 0 S)) :
    P.sliceNorm 7 f t ≤ max (P.sliceNorm 6 f t) (P.sliceNorm ⊤ f t) :=
  norm_intermediate (slice_continuous hf ht).norm.measurable (by norm_num) (by norm_num) le_top

end Curvature.ProductSlab.FixedPhase
