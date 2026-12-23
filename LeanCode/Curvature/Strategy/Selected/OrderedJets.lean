import Curvature.Exterior.Input
import Curvature.Initial.Cap.Data

/-!
# Ordered derivative arrays from multi-index bounds

For `st:fd152-4:reference-exterior`. By `st:xb-031:commuting-partials` the `3^l` ordered partials of
order `l` of a smooth function are multi-index partials. Hence the array `D_x^l f` costs at most
`3^{l/2}` times the largest multi-index partial. Constants do not enter for `l ≥ 1`, and a linear
map which does not increase lengths does not increase the array.
-/

open Set
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Strategy.Selected

open Exterior (scaledNorm)
open Extension.Classical (classicalPartial)
open Harmonic (X)
open Initial.Cap (ordered ordered_sq)
open Sobolev (directional)
open Weighted (Index JetIndex StringIndex degree degree_multiplicity directions directions_perm)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : X → E} {x : X}

theorem directional_smooth (hf : ContDiff ℝ ∞ f) (vs : List X) :
    ContDiff ℝ ∞ (directional vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

/-- Directional derivatives of an affine image. The constant enters only at order zero. -/
theorem directional_affine (L : E →L[ℝ] F) (c : F) (hf : ContDiff ℝ ∞ f) :
    ∀ vs : List X, directional vs (fun y => L (f y) + c) =
      fun y => L (directional vs f y) + if vs = [] then c else 0
  | [] => by simp [directional]
  | v :: vs => by
    funext y
    have hd := ((directional_smooth hf vs).differentiable (by simp) y).hasFDerivAt
    have h := (L.hasFDerivAt.comp y hd).add_const (if vs = [] then c else 0)
    rw [directional,directional_affine L c hf vs]
    refine (congrArg (fun A : X →L[ℝ] F => A v) h.fderiv).trans ?_
    simp [directional]

/-- An ordered array of order `l` costs at most `3^{l/2}` times the multi-index partials. -/
theorem ordered_le (hf : ContDiff ℝ ∞ f) {l : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ γ : Index, degree γ = l → ‖classicalPartial γ f x‖ ≤ B) :
    ‖ordered l f x‖ ≤ √(3^l) * B := by
  have h₁ (a : StringIndex l) : ‖directional (directions a) f x‖ ≤ B := by
    rw [Sobolev.directional_perm (j := l) isOpen_univ
      (hf.of_le (by exact_mod_cast le_top)).contDiffOn (by simp [directions]) (directions_perm a)
        (mem_univ x)]
    exact h _ (degree_multiplicity a)
  rw [← Real.sqrt_sq hB,← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [ordered_sq]
  refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h₁ a) 2).trans_eq ?_
  simp

/-- The array of an affine image, for positive orders or without a constant. -/
theorem ordered_affine (hf : ContDiff ℝ ∞ f) {L : E →L[ℝ] F} (hL : ∀ v, ‖L v‖ ≤ ‖v‖) {c : F}
    {l : ℕ} (hc : 1 ≤ l ∨ c = 0) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ γ : Index, degree γ = l → ‖classicalPartial γ f x‖ ≤ B) :
    ‖ordered l (fun y => L (f y) + c) x‖ ≤ √(3^l) * B := by
  refine le_trans ?_ (ordered_le hf hB h)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [ordered_sq,ordered_sq]
  refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [directional_affine L c hf]
  have h₀ : (if directions a = [] then c else 0) = 0 := by
    rcases hc with hl | rfl
    · refine if_neg fun h => ?_
      have h' := congrArg List.length h
      simp only [directions,List.length_map,List.length_ofFn,List.length_nil] at h'
      omega
    · exact ite_self _
  rw [h₀]
  exact (congrArg norm (add_zero _)).trans_le (hL _)

/-- Each multi-index partial costs its own power of the radius. -/
theorem partial_le {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) {U : Set X} {m : ℕ}
    (h : scaledNorm R U m f ≤ ENNReal.ofReal B) (hx : x ∈ U) {γ : Index} (hγ : degree γ ≤ m) :
    R ^ degree γ * ‖classicalPartial γ f x‖ ≤ B := by
  refine (ENNReal.ofReal_le_ofReal_iff hB).mp (le_trans ?_ h)
  rw [ENNReal.ofReal_mul (pow_nonneg hR.le _),ofReal_norm]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le)
    (Finset.mem_univ (⟨γ,Weighted.mem_indices.mpr hγ⟩ : JetIndex m)))
  exact mul_le_mul_right (le_iSup₂ (f := fun y (_ : y ∈ U) => ‖classicalPartial γ f y‖ₑ) x hx) _

end Curvature.Strategy.Selected
