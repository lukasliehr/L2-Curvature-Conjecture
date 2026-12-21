import Curvature.Parabolic.Graph.CoefficientMap.Membership

/-!
# Cartesian words in the five matrix slots

A derivative of a differentiated metric entry appends one
Cartesian letter. Every other slot uses only the original word.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Coefficient

open RicciCoordinates (grad)
open Sobolev (axis directional)

section Linear

variable {V₀ V₁ V₂ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]

theorem directional_smooth {f : V₀ → V₁} (hf : ContDiff ℝ ∞ f) (l : List V₀) :
    ContDiff ℝ ∞ (directional l f) := by
  induction l with
  | nil => exact hf
  | cons v l ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem directional_pre (L : V₀ →L[ℝ] V₁) {f : V₁ → V₂}
    (hf : ContDiff ℝ ∞ f) (l : List V₀) :
    directional l (f ∘ L) = directional (l.map L) f ∘ L := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext x
    rw [directional,ih]
    have hd := (directional_smooth hf (l.map L)).differentiable (by simp) (L x)
    exact DFunLike.congr_fun (hd.hasFDerivAt.comp x L.hasFDerivAt).fderiv v

theorem directional_post (L : V₁ →L[ℝ] V₂) {f : V₀ → V₁}
    (hf : ContDiff ℝ ∞ f) (l : List V₀) :
    directional l (L ∘ f) = L ∘ directional l f := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext x
    rw [directional,ih]
    have hd := (directional_smooth hf l).differentiable (by simp) x
    exact DFunLike.congr_fun (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv v

end Linear

theorem append_axis (g : Field) (l : List (Fin 3)) (i : Fin 3) :
    directional ((l ++ [i]).map axis) g =
      directional (l.map axis) (fun x => grad g x i) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,List.map_cons,List.map_cons,directional,ih]; rfl

variable {g k : Field} {R M : ℝ} {n : ℕ}

theorem fields_bound (h : Data R g k) (hm : size (n+1) g k ≤ M)
    (l : List (Fin 3)) (hp : 0 < l.length) (hl : l.length ≤ n)
    (x : Ambient) (i : Slot) : ‖directional (l.map axis) (fields g k i) x‖ ≤ M := by
  rcases i with a|b
  · have hb := metric_bound h hm (l ++ [a]) (by simp) (by simp [hl]) x
    rw [append_axis] at hb
    exact hb
  · fin_cases b
    · exact metric_bound h hm l hp (hl.trans (Nat.le_succ n)) x
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans
        (data_bound h hm l (hl.trans (Nat.le_succ n)) x)

end Curvature.Parabolic.Graph.Coefficient
