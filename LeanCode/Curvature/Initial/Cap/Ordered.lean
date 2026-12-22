import Curvature.Initial.Cap.Shell

/-!
# Ordered derivatives on normalized annuli

Lemma 72.17, `st:a16-optical-cap:metric`. First estimate the
full array of a fixed order by the square-sum count of its
multi-indices. Only then take the sum of the suprema. Under
dilation each ordered entry carries the same radial power.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.Cap
open Extension.Classical (Word toIndex classicalPartial sum_word_bounds X)
open Extension.Classical.Final (partial_rescale partial_rescale_smul)
open Weighted (JetIndex StringIndex directions multiplicity degree_multiplicity)
open Sobolev (directional)
open Annulus (cNorm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l m : ℕ} {R : ℝ} {f : X → E} {x : X} {K : Set X}

theorem ordered_entry (hf : ContDiff ℝ ∞ f) (x : X) (a : StringIndex l) :
    ordered l f x a = classicalPartial (multiplicity a) f x :=
  congrFun (Annulus.Auxiliary.word_eq hf (List.ofFn a)) x

theorem ordered_bound (hf : ContDiff ℝ ∞ f) (hx : x ∈ K) (hl : l ≤ m) :
    ‖ordered l f x‖ₑ ≤ ENNReal.ofReal (√(m.factorial:ℝ)) * cNorm K m f := by
  let u := fun a : JetIndex m => ⨆ z ∈ K, ‖classicalPartial a.val f z‖ₑ
  have hh (a : JetIndex m) : ‖classicalPartial a.val f x‖ₑ ≤ u a :=
    le_iSup₂_of_le x hx le_rfl
  have he : ‖ordered l f x‖ₑ ^ 2 = ∑ a : StringIndex l, ‖ordered l f x a‖ₑ ^ 2 := by
    simp only [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),PiLp.norm_sq_eq_of_L2,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  apply Weighted.le_of_sq_eNorm
  rw [he,mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity),
    ENNReal.ofReal_natCast]
  have hw := (sum_word_bounds (fun a : JetIndex m => u a ^ 2)).2
  rw [Fintype.sum_sigma] at hw
  refine le_trans ?_ (hw.trans (mul_le_mul_right ?_ _))
  · let i : Fin (m+1) := ⟨l,Nat.lt_succ_of_le hl⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin (m+1) =>
      ∑ a : StringIndex j.val, u (toIndex (m := m) ⟨j,a⟩) ^ 2) (fun _ _ => zero_le)
      (Finset.mem_univ i))
    refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ zero_le ?_ _
    rw [ordered_entry hf]
    exact hh (toIndex (m := m) ⟨i,a⟩)
  · change ∑ a, u a ^ 2 ≤ (∑ a, u a) ^ 2
    rw [sq,Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [sq]
    exact mul_le_mul_right (Finset.single_le_sum (f := u) (fun _ _ => zero_le)
      (Finset.mem_univ a)) _

theorem ordered_rescale (hf : ContDiff ℝ ∞ f) (hR : 0 < R) (l : ℕ) (x : X) :
    ‖ordered l (fun y => f (R • y)) x‖ = R^l * ‖ordered l f (R • x)‖ := by
  have hu : ContDiff ℝ ∞ (fun y => f (R • y)) := hf.comp (contDiff_id.const_smul _)
  have he : ordered l (fun y => f (R • y)) x = R^l • ordered l f (R • x) := by
    apply PiLp.ext
    intro a
    rw [ordered_entry hu,partial_rescale hf hR,degree_multiplicity,
      PiLp.smul_apply,ordered_entry hf]
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity)]

theorem ordered_rescale_smul (hf : ContDiff ℝ ∞ f) (hR : 0 < R) (l : ℕ) (x : X) :
    ‖ordered l (fun y => R • f (R • y)) x‖ = R^(l+1) * ‖ordered l f (R • x)‖ := by
  have hu : ContDiff ℝ ∞ (fun y => R • f (R • y)) :=
    (hf.comp (contDiff_id.const_smul _)).const_smul _
  have he : ordered l (fun y => R • f (R • y)) x = R^(l+1) • ordered l f (R • x) := by
    apply PiLp.ext
    intro a
    rw [ordered_entry hu,partial_rescale_smul hf hR,degree_multiplicity,
      PiLp.smul_apply,ordered_entry hf]
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity)]

end Curvature.Initial.Cap
