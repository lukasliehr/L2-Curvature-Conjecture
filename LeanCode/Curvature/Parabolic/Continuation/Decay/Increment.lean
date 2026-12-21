import Curvature.Parabolic.Continuation.Decay.Basic

/-!
# Derivative bounds from short increments

Lemma 21.15. Rescale each signed segment to the unit time interval.
Two applications of the mean value inequality give a quadratic error.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Continuation.Decay
open Graph (Plane)
open Weight (power bracket)
open Pointwise (Point strip)

private theorem unit_increment {g g' g'' : ℝ → ℝ} {D : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t)
    (hd' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt g' (g'' t) (Icc 0 1) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖g'' t‖ ≤ D) :
    ‖g' 0‖ ≤ ‖g 1‖ + ‖g 0‖ + D := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have ho : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hD := (norm_nonneg _).trans (hb _ hz)
  have hl (t) (ht : t ∈ Icc (0:ℝ) 1) : ‖g' t - g' 0‖ ≤ D := by
    refine ((convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le hd' hb hz ht).trans ?_
    rw [sub_zero,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_right hD ht.2
  have h (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun s => g s - s * g' 0) (g' t - g' 0) (Icc 0 1) t :=
    (hd t ht).sub (hasDerivAt_mul_const _).hasDerivWithinAt
  have he := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le h hl hz ho
  simp only [one_mul,zero_mul,sub_zero,norm_one,mul_one] at he
  calc
    _ = ‖(g 1 - g 0) - (g 1 - g' 0 - g 0)‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) he)

private theorem sign_choice {a b s h u : ℝ} (hs : s ∈ Icc a b) (hh : 0 < h)
    (hu : |h*u| ≤ (b-a)/2) :
    ∃ δ : ℝ, |δ| = h ∧ s + δ*u ∈ Icc a b := by
  rcases abs_le.mp hu with ⟨hl,hr⟩
  rcases hs with ⟨ha,hb⟩
  rcases le_total (h*u) 0 with h₁ | h₁ <;> rcases le_total (a+b) (2*s) with h₂ | h₂
  · exact ⟨h,abs_of_pos hh,by constructor <;> linarith⟩
  · exact ⟨-h,by rw [abs_neg,abs_of_pos hh],by constructor <;> linarith⟩
  · exact ⟨-h,by rw [abs_neg,abs_of_pos hh],by constructor <;> linarith⟩
  · exact ⟨h,abs_of_pos hh,by constructor <;> linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {K P : Set E} {r : Point E → ℝ} {n : ℕ}

theorem segment (w : Point E) {x : Point E} (hx : x ∈ strip a b K)
    {d h : ℝ} (hh : 0 < h) (hb : h * ‖w‖ ≤ min d (min 1 ((b-a)/2))) :
    ∃ δ : ℝ, |δ| = h ∧ ‖(x + δ • w).2.2 - x.2.2‖ ≤ 1 ∧
      MapsTo (fun t : ℝ => x + t • δ • w) (Icc 0 1) (strip a b (cthickening d K)) := by
  have ht : |h*w.2.1| ≤ (b-a)/2 := by
    rw [abs_mul,abs_of_pos hh,← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((norm_fst_le w.2).trans (norm_snd_le w)) hh.le).trans
      ((le_min_iff.mp (le_min_iff.mp hb).2).2)
  obtain ⟨δ,he,hδ⟩ := sign_choice hx.2.1 hh ht
  have hd : ‖δ • w‖ ≤ min d (min 1 ((b-a)/2)) := by
    rw [norm_smul,Real.norm_eq_abs,he]
    exact hb
  refine ⟨δ,he,?_,?_⟩
  · change ‖x.2.2 + (δ • w).2.2 - x.2.2‖ ≤ 1
    rw [add_sub_cancel_left]
    exact ((norm_snd_le _).trans (norm_snd_le _)).trans (le_min_iff.mp (le_min_iff.mp hd).2).1
  intro t ht
  refine ⟨closedBall_subset_cthickening hx.1 d ?_,?_,mem_univ _⟩
  · rw [mem_closedBall,dist_eq_norm]
    change ‖x.1 + (t • δ • w).1 - x.1‖ ≤ d
    rw [add_sub_cancel_left]
    refine (norm_fst_le _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (le_min_iff.mp hd).1
  · change x.2.1 + t * (δ * w.2.1) ∈ Icc a b
    rw [show x.2.1 + t * (δ * w.2.1) = (1-t) • x.2.1 + t • (x.2.1 + δ*w.2.1)
      by simp only [smul_eq_mul]; ring]
    exact convex_Icc a b hx.2.1 hδ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)

theorem increment (hu : UniqueDiffOn ℝ (strip a b P))
    (hs : ContDiffOn ℝ ∞ r (strip a b P)) (v : Fin n → Point E)
    {x w : Point E} {δ D : ℝ} (hK : K ⊆ P)
    (hm : MapsTo (fun t : ℝ => x + t • δ • w) (Icc 0 1) (strip a b K))
    (hd : ∀ z ∈ strip a b K, ‖jet a b P r (Fin.cons w (Fin.cons w v)) z‖ ≤ D) :
    |δ| * ‖jet a b P r (Fin.cons w v) x‖ ≤
      ‖jet a b P r v (x + δ • w)‖ + ‖jet a b P r v x‖ + |δ| ^ 2 * D := by
  have h : MapsTo (fun t : ℝ => x + t • δ • w) (Icc 0 1) (strip a b P) :=
    fun t ht => ⟨hK (hm ht).1,(hm ht).2⟩
  have ht := unit_increment (fun _ ht => jet_segment hu hs v h ht)
    (fun _ ht => (jet_segment hu hs (Fin.cons w v) h ht).const_mul δ)
    (D := |δ|^2 * D) (fun t ht => by
      rw [norm_mul,norm_mul,Real.norm_eq_abs,← mul_assoc,← sq]
      exact mul_le_mul_of_nonneg_left (hd _ (hm ht)) (sq_nonneg _))
  simpa only [zero_smul,add_zero,one_smul,norm_mul,Real.norm_eq_abs] using ht

end Curvature.Parabolic.Continuation.Decay
