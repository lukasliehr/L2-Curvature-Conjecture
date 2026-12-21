import Curvature.Parabolic.Continuation.ForcingFive.Expansion.Chain
import Curvature.Parabolic.Continuation.ForcingFive.Expansion.Terms

/-!
# Differentiating one product of slope entries

The list of hits distinguishes different positions even when
their entries agree. The empty product has no derivative terms.
-/

open scoped ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive.Expansion
open Graph (Plane)
open Sobolev (axis classicalGradient directional directional_contDiff)

private theorem list_mul {α : Type*} (v : ℝ) (l : List α) (f : α → ℝ) :
    (l.map (fun x => v * f x)).sum = v * (l.map f).sum := by
  induction l <;> simp [mul_add, *]

def products (fs : List Factor) (r : Plane → ℝ) (x : Plane) :=
  (fs.map (fun f => f.value r x)).prod

theorem products_cons (f : Factor) (fs : List Factor) (r : Plane → ℝ) (x : Plane) :
    products (f :: fs) r x = f.value r x * products fs r x := by simp [products]

variable {r : Plane → ℝ} (hr : ContDiff ℝ ∞ r)
include hr

theorem factor_smooth (f : Factor) : ContDiff ℝ ∞ (f.value r) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) f.comp).contDiff.comp
    (directional_contDiff (Ordered.gradient_smooth hr) (f.word.map axis))

theorem factor_derivative (f : Factor) (i : Fin 2) (x : Plane) :
    fderiv ℝ (f.value r) x (axis i) = Factor.value ⟨i::f.word,f.comp⟩ r x := by
  have hc := (directional_contDiff (Ordered.gradient_smooth hr)
    (f.word.map axis)).differentiable (by simp) x
  exact DFunLike.congr_fun
    ((EuclideanSpace.proj f.comp).hasFDerivAt.comp x hc.hasFDerivAt).fderiv (axis i)

theorem products_smooth (fs : List Factor) : ContDiff ℝ ∞ (products fs r) := by
  induction fs with
  | nil => exact contDiff_const
  | cons f fs ih =>
    rw [show products (f::fs) r = _ from funext (products_cons f fs r)]
    exact (factor_smooth hr f).mul ih

theorem products_derivative (fs : List Factor) (i : Fin 2) (x : Plane) :
    fderiv ℝ (products fs r) x (axis i) =
      ((hits i fs).map (fun gs => products gs r x)).sum := by
  induction fs with
  | nil =>
    change fderiv ℝ (fun _ : Plane => (1:ℝ)) x (axis i) = (0:ℝ)
    simp
  | cons f fs ih =>
    rw [show products (f::fs) r = _ from funext (products_cons f fs r),
      fderiv_fun_mul ((factor_smooth hr f).differentiable (by simp) x)
        ((products_smooth hr fs).differentiable (by simp) x)]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,factor_derivative hr,
      ih,hits,List.map_cons,List.map_map,List.sum_cons,Function.comp_def,products_cons]
    rw [list_mul]
    ring

variable {a : Family} (ha : ∀ j, ContDiff ℝ ∞ (a j)) (s : ℝ)
include ha

theorem value_smooth (t : Term) : ContDiff ℝ ∞ (t.value a s r) :=
  (composite_smooth s hr ha t).mul (products_smooth hr t.factors)

theorem value_derivative (t : Term) (i : Fin 2) (x : Plane) :
    fderiv ℝ (t.value a s r) x (axis i) =
      ((step i t).map fun u => u.value a s r x).sum := by
  change fderiv ℝ (fun y => composite a s r t y * products t.factors r y) x (axis i) = _
  rw [fderiv_fun_mul ((composite_smooth s hr ha t).differentiable (by simp) x)
    ((products_smooth hr t.factors).differentiable (by simp) x)]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,products_derivative hr,
    composite_derivative s hr ha,step,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
  simp only [Term.value,composite,graphJet,products,List.map_cons,List.prod_cons,
    Factor.value,List.map_nil,directional]
  rw [list_mul]
  ring

end Curvature.Parabolic.Continuation.ForcingFive.Expansion
