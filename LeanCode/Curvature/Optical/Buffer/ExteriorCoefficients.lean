import Curvature.Optical.Buffer.MixedAngular
import Curvature.Optical.Buffer.PreparedExterior

/-!
# Ordered derivatives of the exterior metric and second form

For `st:fd115-1:exterior-input`. The scaled norms of the coefficient theorem bound every Cartesian
derivative of `g_t-I` and `k` on the annulus `A_R`, and counting squares gives the arrays of all
ordered derivatives.
-/

open Set
open scoped ContDiff ENNReal Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Optical.Buffer

open Angular (Space)
open Exterior (radius enlargedEnvelope scaledNorm)
open Sobolev (axis MultiIndex coordinateDirections directional)
open Weighted (degree)

/-- Each term of a scaled norm is bounded by the norm. -/
theorem scaled_term {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : ℝ} (hR : 0 < R)
    {U : Set Space} {m : ℕ} (u : Space → V) {γ : MultiIndex 3} (hγ : degree γ ≤ m) {x : Space}
    (hx : x ∈ U) : ENNReal.ofReal (R ^ degree γ * ‖directional (coordinateDirections γ) u x‖) ≤
      scaledNorm R U m u := by
  let f : Weighted.JetIndex m → ℝ≥0∞ := fun γ => ENNReal.ofReal (R ^ degree γ.val) *
    ⨆ x ∈ U, ‖Extension.Classical.classicalPartial γ.val u x‖ₑ
  have h1 : f ⟨γ,Weighted.mem_indices.mpr hγ⟩ ≤ scaledNorm R U m u :=
    Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ _)
  refine le_trans ?_ h1
  rw [ENNReal.ofReal_mul (by positivity),ofReal_norm]
  exact mul_le_mul_right (le_iSup₂ (f := fun x (_ : x ∈ U) =>
    ‖Extension.Classical.classicalPartial γ u x‖ₑ) x hx) _

namespace PreparedBuffer

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : Preparation p} {S h η I₀ : ℝ}
    (D : PreparedBuffer P S h η I₀) {t : ℝ} {j : ℕ}

/-- The matrix `g_t - I` in the Cartesian coordinates. -/
def metricDefect (t : ℝ) (y : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  coefMatrix (D.slab.slice (t,y)) - 1

/-- The matrix of the second form in the Cartesian coordinates. -/
def secondMatrix (t : ℝ) (y : Space) : Matrix (Fin 3) (Fin 3) ℝ := coefMatrix (D.slab.k (t,y))

variable (hj : P.R ≤ radius j) (ht : t ∈ Icc 0 S) {x : Space}
    (hx : x ∈ Exterior.annulus (radius j))

theorem metricDefect_smooth (ht : t ∈ Icc 0 S) : ContDiff ℝ ∞ (D.metricDefect t) := by
  have h : ContDiff ℝ ∞ fun y => (D.fields D.e).spatial t y :=
    D.normal_prefix.input.product_metric.spatial ht
  have he : D.metricDefect t = fun y => (D.fields D.e).spatial t y - 1 :=
    funext fun y => congrArg (· - 1) (D.fields_spatial D.e ht y).symm
  rw [he]
  exact h.sub contDiff_const

theorem secondMatrix_smooth (ht : t ∈ Icc 0 S) : ContDiff ℝ ∞ (D.secondMatrix t) := by
  let d := D.normal_prefix.input.phase D.phaseInput le_rfl
  have h := Exterior.WaveFormula.k_smooth d
  have h1 : ContDiffOn ℝ ∞ (fun y : Space => Exterior.WaveFormula.k d t y) univ :=
    h.comp (contDiffOn_const.prodMk contDiffOn_id) fun y _ => ⟨ht,mem_univ y⟩
  have he : D.secondMatrix t = Exterior.WaveFormula.k d t :=
    ((D.normal_prefix.input.phase_k D.phaseInput le_rfl ht).trans
      (funext fun y => D.fields_k D.e ht y)).symm
  rw [he]
  exact contDiffOn_univ.mp h1

include hj ht hx

/-- The bounds of the coefficient theorem for a multi-index of degree `r`. -/
theorem coefficient_term {r : ℕ} (γ : MultiIndex 3) (hγ : degree γ = r) :
    ‖directional (coordinateDirections γ) (D.metricDefect t) x‖ ≤
        P.coef r * radius j ^ (-(1/2:ℝ) - r) * enlargedEnvelope η D.e j ∧
      radius j * ‖directional (coordinateDirections γ) (D.secondMatrix t) x‖ ≤
        P.coef r * radius j ^ (-(1/2:ℝ) - r) * enlargedEnvelope η D.e j := by
  have hR := Exterior.radius_pos j
  have hb : radius P.jb ≤ radius j := by
    have h1 := P.far
    have h2 : radius P.jE ≤ P.R := P.Rext_le
    linarith [Exterior.radius_pos P.jb]
  have h := (D.coefficient_bounds j r hb).1.forms t ht
  have he : (D.fields D.e).enlarged η j = radius j ^ (-(1/2:ℝ)) * enlargedEnvelope η D.e j :=
    Exterior.PhaseScales.enlarged_eq _ _ _
  have h0 : 0 ≤ P.coef r * (radius j ^ (-(1/2:ℝ)) * enlargedEnvelope η D.e j) :=
    mul_nonneg (P.coefficients.positive r).le (mul_nonneg (Real.rpow_nonneg hR.le _)
      (Exterior.enlargedEnvelope_nonneg D.exterior.nonneg j))
  have hs : (D.fields D.e).spatial t - 1 = D.metricDefect t :=
    funext fun y => congrArg (· - 1) (D.fields_spatial D.e ht y)
  have hk : (D.fields D.e).k t = D.secondMatrix t := funext fun y => D.fields_k D.e ht y
  rw [hs,hk,he] at h
  have hp : P.coef r * radius j ^ (-(1/2:ℝ) - r) * enlargedEnvelope η D.e j =
      (radius j ^ r)⁻¹ * (P.coef r * (radius j ^ (-(1/2:ℝ)) * enlargedEnvelope η D.e j)) := by
    rw [Real.rpow_sub hR,Real.rpow_natCast]
    ring
  have hr : 0 < radius j ^ r := pow_pos hR r
  have h1 := (scaled_term hR (D.metricDefect t) hγ.le hx).trans (le_self_add.trans h)
  have h2 := (mul_le_mul_right (scaled_term hR (D.secondMatrix t) hγ.le hx)
    (ENNReal.ofReal (radius j))).trans (le_add_self.trans h)
  rw [← ENNReal.ofReal_mul hR.le] at h2
  rw [ENNReal.ofReal_le_ofReal_iff h0,hγ] at h1 h2
  rw [hp]
  constructor
  · rwa [le_inv_mul_iff₀ hr]
  · rw [le_inv_mul_iff₀ hr]
    linarith

/-- The coefficients at all orders. -/
theorem coefficient_orders (r : ℕ) : cartesianPartials r (D.metricDefect t) x +
      radius j * cartesianPartials r (D.secondMatrix t) x ≤
    2 * √3 ^ r * P.coef r * radius j ^ (-(1/2:ℝ) - r) * enlargedEnvelope η D.e j := by
  have hR := Exterior.radius_pos j
  let N := P.coef r * radius j ^ (-(1/2:ℝ) - r) * enlargedEnvelope η D.e j
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (P.coefficients.positive r).le
    (Real.rpow_nonneg hR.le _)) (Exterior.enlargedEnvelope_nonneg D.exterior.nonneg j)
  have h1 := cartesianPartials_le (r := r) isOpen_univ (D.metricDefect_smooth ht).contDiffOn
    (mem_univ x) hN fun γ hγ => (D.coefficient_term hj ht hx γ hγ).1
  have h2 := cartesianPartials_le (r := r) isOpen_univ (D.secondMatrix_smooth ht).contDiffOn
    (mem_univ x) (div_nonneg hN hR.le) fun γ hγ => by
      rw [le_div_iff₀' hR]
      exact (D.coefficient_term hj ht hx γ hγ).2
  have h3 : radius j * cartesianPartials r (D.secondMatrix t) x ≤ √3 ^ r * N := by
    refine (mul_le_mul_of_nonneg_left h2 hR.le).trans_eq ?_
    field_simp
  calc _ ≤ √3 ^ r * N + √3 ^ r * N := add_le_add h1 h3
    _ = _ := by simp only [N]; ring

/-- The second display: `|∂_xg_t|_e + |k|_e`. -/
theorem coefficient_jets : cartesianPartials 1 (fun y => coefMatrix (D.slab.slice (t,y))) x +
      ‖coefMatrix (D.slab.k (t,x))‖ ≤
    (4 * P.coef 1 + 2 * P.coef 0) * radius j ^ (-(3/2:ℝ)) * enlargedEnvelope η D.e j := by
  have hR := Exterior.radius_pos j
  have hE := Exterior.enlargedEnvelope_nonneg D.exterior.nonneg j (η := η)
  have h0 (r : ℕ) (f : Space → Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ cartesianPartials r f x :=
    Real.sqrt_nonneg _
  have h1 := D.coefficient_orders hj ht hx 1
  have h2 := D.coefficient_orders hj ht hx 0
  have h3 : √3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩
  have he : cartesianPartials 1 (fun y => coefMatrix (D.slab.slice (t,y))) x =
      cartesianPartials 1 (D.metricDefect t) x := by
    rw [cartesianPartials_one,cartesianPartials_one]
    have h4 : fderiv ℝ (D.metricDefect t) x =
      fderiv ℝ (fun y => coefMatrix (D.slab.slice (t,y))) x := fderiv_sub_const _
    exact congrArg (fun L : Space →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ =>
      √(∑ i, ‖L (axis i)‖ ^ 2)) h4.symm
  have hx1 : radius j ^ (-(1/2:ℝ) - ((1:ℕ):ℝ)) = radius j ^ (-(3/2:ℝ)) := by norm_num
  have hx0 : radius j ^ (-(1/2:ℝ) - ((0:ℕ):ℝ)) = radius j * radius j ^ (-(3/2:ℝ)) := by
    rw [← Real.rpow_one_add' hR.le (by norm_num)]
    norm_num
  have hC := (P.coefficients.positive 1).le
  have hQ : 0 ≤ P.coef 1 * radius j ^ (-(3/2:ℝ)) * enlargedEnvelope η D.e j := by positivity
  rw [hx1,pow_one] at h1
  rw [hx0,pow_zero] at h2
  have h5 : cartesianPartials 1 (D.metricDefect t) x ≤
      4 * P.coef 1 * radius j ^ (-(3/2:ℝ)) * enlargedEnvelope η D.e j := by
    refine (le_add_of_nonneg_right (mul_nonneg hR.le (h0 1 (D.secondMatrix t)))).trans
      (h1.trans ?_)
    nlinarith
  have h6 : radius j * ‖D.secondMatrix t x‖ ≤
      radius j * (2 * P.coef 0 * radius j ^ (-(3/2:ℝ)) * enlargedEnvelope η D.e j) := by
    rw [← cartesianPartials_zero (D.secondMatrix t) x]
    refine (le_add_of_nonneg_left (h0 0 (D.metricDefect t))).trans (h2.trans_eq ?_)
    ring
  have h7 := le_of_mul_le_mul_left h6 hR
  rw [he]
  refine (add_le_add h5 h7).trans_eq ?_
  ring

end PreparedBuffer
end Curvature.Optical.Buffer
