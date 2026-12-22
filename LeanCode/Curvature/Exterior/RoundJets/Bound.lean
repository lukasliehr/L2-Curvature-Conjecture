import Curvature.Exterior.RoundJets.Joint

/-!
# Uniform joint jets of successive round derivatives

At each angular step one derivative is spent or a tensor slot
receives a correction. For `st:fd094-2:round-jets`, bound both
possibilities with one factor depending only on the total order.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.RoundJets

open Angular (Sphere Space)
open Initial.Cap.Outer (Pair lift)
open Optical.JetProducts (jet nonneg jet_le term mono derivative)
open Graph.JetBound (finite)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : Space × Sphere → E}
    {s : Set Pair} {x : Pair} {m r j : ℕ} {B : ℝ}

theorem jet_isometry (L : E ≃ₗᵢ[ℝ] G) (f : Pair → E) (x : Pair) (r : ℕ) :
    jet r (L ∘ f) x = jet r f x := by
  simp only [jet,LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]

theorem jet_sub {f g : Pair → E} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (r : ℕ) :
    jet r (f-g) x ≤ jet r f x + jet r g x := by
  refine jet_le fun k hk => ?_
  rw [iteratedFDeriv_sub_apply (hf.of_le (finite k)) (hg.of_le (finite k))]
  exact (norm_sub_le _ _).trans (add_le_add (term hk) (term hk))

theorem jet_vertical {A : Pair → E} (ha : ContDiffAt ℝ ∞ A x) (r : ℕ) :
    jet r (vertical E ∘ fderiv ℝ A) x ≤ jet (r+1) A x := by
  refine le_trans (b := jet r (fderiv ℝ A) x) (jet_le fun k hk => ?_) derivative
  have hd := ha.fderiv_right (m := ∞) (by simp)
  exact ((vertical E).norm_iteratedFDeriv_comp_left hd (finite k)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (vertical_le E)).trans (term hk))

theorem step_bound {A : Pair → Tensor E j} (ha : ContDiffAt ℝ ∞ A x) (hr : r ≤ m)
    (hj : j ≤ m) (hb : jet m coefficients x ≤ B) :
    jet r (step A) x ≤ (1 + 2^m * (m:ℝ) * B) * jet (r+1) A x := by
  have hd := (vertical (Tensor E j)).contDiff.contDiffAt.comp x
    (ha.fderiv_right (m := ∞) (by simp))
  have hc := ((correct E j).contDiff.contDiffAt.comp x ha).clm_apply
    coefficients.contDiff.contDiffAt
  have hh := Optical.JetProducts.bilinear (correct E j) ha coefficients.contDiff.contDiffAt r
  have hv : ‖correct E j‖ ≤ (m : ℝ) :=
    (correct_le E j).trans (by exact_mod_cast hj)
  have he : jet r coefficients x ≤ B := (mono hr).trans hb
  have hm : jet r A x ≤ jet (r+1) A x := mono (Nat.le_succ _)
  have hn : 0 ≤ jet (r+1) A x := nonneg
  have hp := pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) hr
  have hi : jet r (step A) x = jet r (vertical (Tensor E j) ∘ fderiv ℝ A -
      (fun x => correct E j (A x) (coefficients x))) x :=
    jet_isometry (E := Chart.Lin Space (Tensor E j)) (G := Tensor E (j+1))
      (uncurry E j) _ x r
  rw [hi]
  refine (jet_sub hd hc r).trans (le_trans (add_le_add (jet_vertical ha r)
    (hh.trans (mul_le_mul (mul_le_mul (mul_le_mul hp hv (norm_nonneg (correct E j)) (by positivity))
      hm nonneg (by positivity)) he nonneg (by positivity)))) ?_)
  exact le_of_eq (by ring)

theorem joint_bound (ho : IsOpen s) (hf : ContDiffOn ℝ ∞ (lift F) s) (hx : x ∈ s)
    (hB : 1 ≤ B) (hb : jet m coefficients x ≤ B) (hr : r + j ≤ m) :
    jet r (joint F j) x ≤ (1 + 2^m * (m:ℝ) * B)^j * jet m (lift F) x := by
  induction j generalizing r with
  | zero =>
    rw [joint_zero,jet_isometry,pow_zero,one_mul]
    exact mono hr
  | succ j ih =>
    have h := (joint_smooth ho hf j).contDiffAt (ho.mem_nhds hx)
    have hpos : 0 ≤ B := zero_le_one.trans hB
    rw [Optical.JetProducts.congr (joint_step_germ ho hf hx j),pow_succ',mul_assoc]
    exact (step_bound h (by omega) (by omega) hb).trans
      (mul_le_mul_of_nonneg_left (ih (r := r+1) (by omega)) (by positivity))

end Curvature.Exterior.RoundJets
