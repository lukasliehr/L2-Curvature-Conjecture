import Curvature.Connection.Temporal.ProductMetric
import Curvature.Geometry.RicciFrames

/-!
# The curvature of a leaf metric near the Euclidean one

For `st:fd038-2:geometry`. The lowered Christoffel symbols are linear in the first derivatives of
the metric. Differentiating the identity `g(γ(v,w),z) = ½(D_v g(w,z) + D_w g(v,z) - D_z g(v,w))`
bounds the derivative of γ without a derivative of the inverse metric, so for `½I ≤ g` the
curvature is at most `3|D²g| + 15|Dg|²`.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Coulomb.Initial

open Harmonic (X)
open Chart (Form IsMetricOn christoffel curvatureValue ricci hasFDerivAt_eval)
open Connection.Temporal (entriesL entries_form)

/-- The square-sum norm of the components bounds a bilinear form. -/
theorem form_le (M : Form X) (u v : X) : |M u v| ≤ ‖entriesL M‖ * ‖u‖ * ‖v‖ := by
  have he : M u v = inner ℝ (euclideanOperator (entriesL M) v) u := by
    rw [entries_form,PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => rfl
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h := ((euclideanOperator (entriesL M)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_frobenius _) (norm_nonneg v))
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg u)).trans_eq (by ring)

section Bounds

variable {H : X → Form X} {W : Set X} {x : X} {a b : ℝ}

/-- Bounds at one point for the first two derivatives of a metric with `½I ≤ H`. -/
structure Sizes (H : X → Form X) (x : X) (a b : ℝ) : Prop where
  lower : ∀ v, (1/2:ℝ) * ‖v‖ ^ 2 ≤ H x v v
  first : ∀ u v w, |fderiv ℝ H x u v w| ≤ a * ‖u‖ * ‖v‖ * ‖w‖
  second : ∀ u v w z, |fderiv ℝ (fderiv ℝ H) x u v w z| ≤ b * ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖
  first_nonneg : 0 ≤ a
  second_nonneg : 0 ≤ b

/-- A vector is controlled by its pairing with the metric. -/
theorem Sizes.vector_le (S : Sizes H x a b) {y : X} {c : ℝ} (hc : 0 ≤ c)
    (h : H x y y ≤ c * ‖y‖) : ‖y‖ ≤ 2 * c := by
  have h₁ := S.lower y
  by_contra hn
  have hp : 0 < ‖y‖ := by
    push Not at hn
    linarith
  nlinarith

variable (hH : IsMetricOn H W) (hx : x ∈ W)
include hH hx

theorem christoffel_le (S : Sizes H x a b) (u v : X) :
    ‖christoffel H x u v‖ ≤ 3 * a * ‖u‖ * ‖v‖ := by
  have ha := S.first_nonneg
  set y := christoffel H x u v
  refine (S.vector_le (c := 3/2 * a * ‖u‖ * ‖v‖) (by positivity) ?_).trans_eq (by ring)
  have h₁ := abs_le.mp (S.first u v y)
  have h₂ := abs_le.mp (S.first v u y)
  have h₃ := abs_le.mp (S.first y u v)
  have h := hH.christoffel_lower hx u v y
  change H x y y = _ at h
  rw [h]
  nlinarith

/-- The derivative of the lowered Christoffel symbols. -/
theorem christoffel_derivative (u v w z : X) :
    H x (fderiv ℝ (christoffel H) x u v w) z =
      1/2 * (fderiv ℝ (fderiv ℝ H) x u v w z + fderiv ℝ (fderiv ℝ H) x u w v z -
        fderiv ℝ (fderiv ℝ H) x u z v w) - fderiv ℝ H x u (christoffel H x v w) z := by
  have hm := hH.isOpen.mem_nhds hx
  have hh := ((hH.smooth.contDiffAt hm).differentiableAt (by simp)).hasFDerivAt
  have hc := ((hH.smooth_christoffel.contDiffAt hm).differentiableAt (by simp)).hasFDerivAt
  have hd := (((hH.smooth.fderiv_of_isOpen hH.isOpen (m := ∞) (by simp)).contDiffAt
    hm).differentiableAt (by simp)).hasFDerivAt
  have h₁ := hasFDerivAt_eval (hh.clm_apply (hasFDerivAt_eval (hasFDerivAt_eval hc v) w)) z
  have h₂ (p q r : X) := hasFDerivAt_eval (hasFDerivAt_eval (hasFDerivAt_eval hd p) q) r
  have h₃ := (((h₂ v w z).add (h₂ w v z)).sub (h₂ z v w)).const_mul (1/2:ℝ)
  have he : (fun y => H y (christoffel H y v w) z) =ᶠ[𝓝 x] fun y =>
      1/2 * (fderiv ℝ H y v w z + fderiv ℝ H y w v z - fderiv ℝ H y z v w) := by
    filter_upwards [hm] with y hy using hH.christoffel_lower hy v w z
  have h := DFunLike.congr_fun ((h₁.congr_of_eventuallyEq he.symm).unique h₃) u
  simp only [ContinuousLinearMap.flip_apply,_root_.add_apply,ContinuousLinearMap.comp_apply,
    _root_.smul_apply,_root_.sub_apply,smul_eq_mul] at h
  linarith

/-- The leaf curvature is bounded by `3|D²g| + 15|Dg|²`. -/
theorem curvature_le (S : Sizes H x a b) (u v z w : X) :
    |curvatureValue H x u v z w| ≤ (3 * b + 15 * a ^ 2) * (‖u‖ * ‖v‖ * ‖z‖ * ‖w‖) := by
  have ha := S.first_nonneg
  have h₁ (u v : X) : |H x (fderiv ℝ (christoffel H) x u v w) z| ≤
      (3/2 * b + 3 * a ^ 2) * (‖u‖ * ‖v‖ * ‖w‖ * ‖z‖) := by
    rw [christoffel_derivative hH hx]
    have q₁ := abs_le.mp (S.second u v w z)
    have q₂ := abs_le.mp (S.second u w v z)
    have q₃ := abs_le.mp (S.second u z v w)
    have q₄ := abs_le.mp ((S.first u (christoffel H x v w) z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (christoffel_le hH hx S v w)
        (by positivity)) (norm_nonneg z)))
    rw [abs_le]
    constructor <;> linarith [q₁.1,q₁.2,q₂.1,q₂.2,q₃.1,q₃.2,q₄.1,q₄.2]
  have h₂ (u v : X) : |H x (christoffel H x u (christoffel H x v w)) z| ≤
      9/2 * a ^ 2 * (‖u‖ * ‖v‖ * ‖w‖ * ‖z‖) := by
    have hy := christoffel_le hH hx S v w
    set y := christoffel H x v w
    have hh : a * ‖u‖ * ‖y‖ * ‖z‖ ≤ a * ‖u‖ * (3 * a * ‖v‖ * ‖w‖) * ‖z‖ := by gcongr
    have q₁ := abs_le.mp (S.first u y z)
    have q₂ := abs_le.mp (S.first y u z)
    have q₃ := abs_le.mp (S.first z u y)
    have h := hH.christoffel_lower hx u y z
    rw [show H x (christoffel H x u y) z = _ from h,abs_le]
    constructor <;> linarith [q₁.1,q₁.2,q₂.1,q₂.2,q₃.1,q₃.2]
  have e₁ := abs_le.mp (h₁ u v)
  have e₂ := abs_le.mp (h₁ v u)
  have e₃ := abs_le.mp (h₂ u v)
  have e₄ := abs_le.mp (h₂ v u)
  rw [curvatureValue,Chart.curvatureOp_apply]
  simp only [map_sub,map_add,_root_.sub_apply,_root_.add_apply]
  rw [abs_le]
  constructor <;> linarith [e₁.1,e₁.2,e₂.1,e₂.2,e₃.1,e₃.2,e₄.1,e₄.2]

/-- The leaf Ricci tensor, by the trace in a frame. -/
theorem ricci_le (S : Sizes H x a b) (hp : ∀ v, v ≠ 0 → 0 < H x v v) (u v : X) :
    |ricci H x u v| ≤ (18 * b + 90 * a ^ 2) * (‖u‖ * ‖v‖) := by
  have ha := S.first_nonneg
  have hb := S.second_nonneg
  obtain ⟨c,hc⟩ := exists_ortho_frame (B := (H x).toBilinForm) (hH.symm x hx) (fun v => hp v)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have hc (i j) : H x (c i) (c j) = if i = j then 1 else 0 := hc i j
  have hn (i) : ‖c i‖ * ‖c i‖ ≤ 2 := by
    have h := S.lower (c i)
    rw [hc,if_pos rfl] at h
    nlinarith
  rw [hH.ricci_signed hx (ε := fun _ => 1) (fun _ => one_mul _) hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin 3) : |1 * curvatureValue H x (c i) u (c i) v| ≤
      (6 * b + 30 * a ^ 2) * (‖u‖ * ‖v‖) := by
    rw [one_mul]
    refine (curvature_le hH hx S _ _ _ _).trans ?_
    have h := mul_le_mul_of_nonneg_left (hn i)
      (by positivity : 0 ≤ (3 * b + 15 * a ^ 2) * (‖u‖ * ‖v‖))
    linarith
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Bounds

end Curvature.Coulomb.Initial
