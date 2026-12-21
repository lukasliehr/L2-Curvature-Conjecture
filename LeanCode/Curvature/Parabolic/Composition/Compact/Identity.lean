import Curvature.Parabolic.Composition.Bounds
import Curvature.Parabolic.Composition.Compact.Size

/-!
# Compact substitution and its first spatial derivatives

Subtract the fixed exterior constant to obtain a compactly supported
Schwartz function. The spatial derivatives of the coefficient have
zero exterior value. The jet derivatives retain their constants as
scalar multipliers on the derivatives of the input.
-/

open Set Filter MeasureTheory
open scoped ENNReal Real InnerProductSpace SchwartzMap LineDeriv
noncomputable section

namespace Curvature.Parabolic.Composition.Compact

open Sobolev (Domain axis)
open Sobolev.Product (size size_nonneg size_mono size_zero size_succ_sq jet dot c c_nonneg)
open Metric
open scoped ContDiff

variable {G : X × Z → ℝ} {y₀ y₁ : X} {r ρ A R : ℝ} {k : ℕ} {q p : 𝓢(X,Z)}

theorem compact (he : Exterior G y₀ y₁ r) (hq : HasCompactSupport q) :
    HasCompactSupport (fun y => G (y,q y) - G (y₁,0)) := by
  refine HasCompactSupport.intro ((isCompact_closedBall y₀ r).union hq) fun y hy => ?_
  have h : y ∉ closedBall y₀ r := fun h => hy (.inl h)
  have hy' : r < ‖y-y₀‖ := by simpa [mem_closedBall,dist_eq_norm] using h
  have hh : y ∉ tsupport q := fun h => hy (.inr h)
  rw [image_eq_zero_of_notMem_tsupport hh,he y hy',sub_self]

def apply (G : X × Z → ℝ) (q : 𝓢(X,Z)) (hG : ContDiff ℝ ∞ G)
    (he : Exterior G y₀ y₁ r) (hq : HasCompactSupport q) : 𝓢(X,ℝ) :=
  (compact he hq).toSchwartzMap
    ((hG.comp (contDiff_id.prodMk q.smooth')).sub contDiff_const)

theorem apply_eq (G : X × Z → ℝ) (q : 𝓢(X,Z)) (hG : ContDiff ℝ ∞ G)
    (he : Exterior G y₀ y₁ r) (hq : HasCompactSupport q) (y : X) :
    apply G q hG he hq y = G (y,q y) - G (y₁,0) := rfl

theorem support (G : X × Z → ℝ) (q : 𝓢(X,Z)) (hG : ContDiff ℝ ∞ G)
    (he : Exterior G y₀ y₁ r) (hq : HasCompactSupport q) :
    HasCompactSupport (apply G q hG he hq) := compact he hq

def term (u : 𝓢(X,ℝ)) (b : ℝ) (v : 𝓢(X,ℝ)) := dot u v + b • v

theorem term_eq (u : 𝓢(X,ℝ)) (b : ℝ) (v : 𝓢(X,ℝ)) (y : X) :
    term u b v y = (u y + b) * v y := by
  change ⟪u y, v y⟫_ℝ + b * v y = _
  rw [RCLike.inner_apply]
  change v y * u y + b * v y = _
  ring

theorem term_sub (u w : 𝓢(X,ℝ)) (b : ℝ) (v s : 𝓢(X,ℝ)) :
    term u b v - term w b s = dot (u-w) v + term w b (v-s) := by
  ext x : 1
  change term u b v x - term w b s x = ⟪u x - w x, v x⟫_ℝ + term w b (v-s) x
  rw [term_eq,term_eq,term_eq,RCLike.inner_apply]
  change _ = v x * (u x - w x) + _ * (v x - s x)
  ring

theorem split (L : X × Z →L[ℝ] ℝ) (i : Fin 2) (z : Z) :
    L (axis i,z) = L (dir (.inl i)) + ∑ a, L (dir (.inr a)) * z a := by
  let J := L.comp (ContinuousLinearMap.inr ℝ X Z)
  have he := congrArg J (Sobolev.sum_coord_axis z)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [show (axis i,z) = dir (.inl i) + (0,z) by simp [dir],map_add]
  refine congrArg (_ + ·) (he.symm.trans ?_)
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem derivative (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (he₁ : r < ‖y₁-y₀‖) (hq : HasCompactSupport q) (i : Fin 2) :
    jet (apply G q hG he hq) (some i) =
      apply (der (.inl i) G) q (der_smooth hG _) (he.deriv hG he₁ _) hq +
        ∑ a : Fin 3, term (apply (der (.inr a) G) q (der_smooth hG _) (he.deriv hG he₁ _) hq)
          (der (.inr a) G (y₁,0)) (dq i a q) := by
  ext y : 1
  have hf := (hG.differentiable (by simp) (y,q y)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).prodMk (q.differentiableAt (x := y)).hasFDerivAt)
  have hh : jet (apply G q hG he hq) (some i) y =
      fderiv ℝ G (y,q y) (axis i, fderiv ℝ q y (axis i)) := by
    change (∂_{axis i} (apply G q hG he hq)) y = _
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact DFunLike.congr_fun (hf.sub_const (G (y₁,0))).fderiv _
  rw [hh,split]
  change _ = apply _ _ _ _ _ y + _
  rw [apply_eq,he.zero hG he₁ i,sub_zero]
  congr 1
  simp only [Fin.sum_univ_three]
  change _ = term _ _ _ y + term _ _ _ y + term _ _ _ y
  simp only [term_eq,apply_eq,sub_add_cancel,dq_apply]
  rfl

theorem jet_sub (u v : 𝓢(X,ℝ)) (i : Fin 2) :
    jet (u-v) (some i) = jet u (some i) - jet v (some i) := by
  exact map_sub (LineDeriv.lineDerivOpCLM ℝ _ (axis i)) u v

end Curvature.Parabolic.Composition.Compact
