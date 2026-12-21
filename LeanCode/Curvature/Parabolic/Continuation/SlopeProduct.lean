import Curvature.Parabolic.Continuation.GN
import Curvature.Parabolic.Continuation.SlopeProduct.Mass
import Curvature.Parabolic.Continuation.SlopeProduct.Products

/-!
# Products of derivatives of the slope

Lemma 21.8 (`st:strip:slope-product`). Apply the interpolation
inequality at the sum of all the orders, including repeated
factors. The constant and exponents also cover a single factor
and zero slope.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.SlopeProduct
open Graph (Plane)
open Sobolev (Hs classicalGradient)
open Ordered (size)
open Threshold (Gstar)
local notation "rep" => Hs.realRepresentative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {r : Plane → ℝ} {u : H 9} {e : ℝ} {m : ℕ}

theorem indexed {ι : Type*} [Fintype ι] [Nonempty ι]
    (hr : ContDiff ℝ ∞ r) (hu : ∀ x, rep u x = r x) (he : ∀ x, ‖classicalGradient r x‖ ≤ e)
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) (hs : ∑ i, n i = m) (hm : m ≤ 6) :
    MemLp (fun x => ∏ i, size (n i) (classicalGradient r) x) 2 volume ∧
      (eLpNorm (fun x => ∏ i, size (n i) (classicalGradient r) x) 2 volume).toReal ≤
        Gstar ^ Fintype.card ι * e ^ (Fintype.card ι-1) *
          ‖realLower (show (m:ℝ)+1 ≤ 9 by norm_cast; omega) 2 ℝ u‖ := by
  have hn' (i) : n i ≤ m := (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans_eq hs
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hm' := (hn i₀).trans_le (hn' i₀)
  have he' := (norm_nonneg _).trans (he 0)
  refine products (f := fun i => size (n i) (classicalGradient r)) hn hs hm' he'
    (norm_nonneg _) ?_
  intro i
  have hg := GN.interpolate (Ordered.gradient_smooth hr) hm'
    (fun j hj => finite hr hu (hj.trans hm)) he (hn i) (hn' i)
  refine ⟨hg.1,hg.2.trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Threshold.C_le hm' hm) (by positivity))
    (Real.rpow_le_rpow lpNorm_nonneg (norm_le hr hu hm) (by positivity))
    (Real.rpow_nonneg lpNorm_nonneg _) (mul_nonneg (zero_le_one.trans Threshold.Gstar_one)
      (by positivity))

theorem estimate (hr : ContDiff ℝ ∞ r) (hu : ∀ x, rep u x = r x)
    (he : ∀ x, ‖classicalGradient r x‖ ≤ e) (_he' : e ≤ 1)
    (l : List ℕ) (hl : l ≠ []) (hi : ∀ i ∈ l, 0 < i) (hm : l.sum ≤ 6) :
    MemLp (fun x => (l.map (fun i => size i (classicalGradient r) x)).prod) 2 volume ∧
      (eLpNorm (fun x => (l.map (fun i => size i (classicalGradient r) x)).prod) 2 volume).toReal ≤
        Gstar ^ l.length * e ^ (l.length-1) *
          ‖realLower (show (l.sum:ℝ)+1 ≤ 9 by norm_cast; omega) 2 ℝ u‖ := by
  haveI : Nonempty (Fin l.length) := ⟨⟨0,List.length_pos_iff.mpr hl⟩⟩
  have hs : ∑ i, l.get i = l.sum := by rw [← Fin.sum_ofFn,List.ofFn_get]
  have hp (x : Plane) : (l.map (fun i => size i (classicalGradient r) x)).prod =
      ∏ i, size (l.get i) (classicalGradient r) x := by
    rw [← Fin.prod_ofFn]
    exact congrArg List.prod ((congrArg (List.map (fun i => size i (classicalGradient r) x))
      (List.ofFn_get l).symm).trans List.map_ofFn)
  simpa only [hp,Fintype.card_fin] using
    indexed hr hu he l.get (fun i => hi _ (List.get_mem l i)) hs hm

end Curvature.Parabolic.Continuation.SlopeProduct
