import Curvature.Analysis.CalderonZygmund.Setting.Multiplier

/-!
# Hessian and Riesz symbols in three dimensions

The zero extension of a bounded Borel symbol on punctured space is
a bounded multiplier. The signed Riesz symbols compose to the negative
of the real Hessian symbol pointwise, including at the origin.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

namespace Symbol

variable (a : {ξ : X // ξ ≠ 0} → ℂ) (ha : Measurable a)
    (B : ℝ) (hb : ∀ x, ‖a x‖ ≤ B)

def extend : Symbol where
  val x := if hx : x ≠ 0 then a ⟨x,hx⟩ else 0
  measurable := by
    refine measurable_of_restrict_of_restrict_compl (s := {x : X | x ≠ 0})
      (measurableSet_singleton (0:X)).compl ?_ ?_
    · convert! ha using 1
      funext x
      exact dif_pos x.property
    · convert! (measurable_const (a := (0:ℂ)) :
        Measurable (fun _ : ({x : X | x ≠ 0}ᶜ : Set X) => (0:ℂ))) using 1
      funext x
      exact dif_neg x.property
  bound := B
  le x := by
    split_ifs
    · exact hb _
    · have h : axis (0 : Fin 3) ≠ 0 := norm_ne_zero_iff.mp (by simp)
      rw [norm_zero]
      exact (norm_nonneg _).trans (hb ⟨_,h⟩)

@[simp] theorem extend_zero : (extend a ha B hb).val 0 = 0 := by simp [extend]

@[simp] theorem extend_apply (x : {ξ : X // ξ ≠ 0}) :
    (extend a ha B hb).val x = a x := by simp [extend,x.property]

end Symbol

def m (i j : Fin 3) (ξ : X) := ξ i * ξ j / ‖ξ‖^2

def r (j : Fin 3) (ξ : X) : ℂ := Complex.I * ((ξ j / ‖ξ‖ : ℝ) : ℂ)

@[simp] theorem m_zero (i j : Fin 3) : m i j 0 = 0 := by simp [m]
@[simp] theorem r_zero (i : Fin 3) : r i 0 = 0 := by simp [r]

theorem coord_div_le (i : Fin 3) (x : X) : |x i / ‖x‖| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [abs_div,abs_of_nonneg (norm_nonneg _),div_le_iff₀ (norm_pos_iff.mpr hx),one_mul,
    ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x i

theorem m_factor (i j : Fin 3) (x : X) : m i j x = x i / ‖x‖ * (x j / ‖x‖) := by
  rw [m,sq,div_mul_div_comm]

theorem m_bound (i j : Fin 3) (x : X) : |m i j x| ≤ 1 := by
  rw [m_factor,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (coord_div_le i x)).trans (coord_div_le j x)

theorem r_bound (i : Fin 3) (x : X) : ‖r i x‖ ≤ 1 := by
  rw [r,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact coord_div_le i x

def hessianSymbol (i j : Fin 3) : Symbol where
  val ξ := m i j ξ
  measurable := Complex.continuous_ofReal.measurable.comp
    ((((EuclideanSpace.proj i).continuous.measurable).mul
      ((EuclideanSpace.proj j).continuous.measurable)).div (measurable_id.norm.pow_const 2))
  bound := 1
  le ξ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact m_bound i j ξ

def rieszSymbol (j : Fin 3) : Symbol where
  val := r j
  measurable := measurable_const.mul (Complex.continuous_ofReal.measurable.comp
    ((EuclideanSpace.proj j).continuous.measurable.div measurable_id.norm))
  bound := 1
  le := r_bound j

def T (i j : Fin 3) : L2 →L[ℂ] L2 := (hessianSymbol i j).op
def riesz (j : Fin 3) : L2 →L[ℂ] L2 := (rieszSymbol j).op

theorem fourier_T (i j : Fin 3) (f : L2) :
    (𝓕 (T i j f) : L2) =ᵐ[volume] fun ξ => (m i j ξ : ℂ) * (𝓕 f : L2) ξ :=
  (hessianSymbol i j).fourier_op f

theorem fourier_riesz (j : Fin 3) (f : L2) :
    (𝓕 (riesz j f) : L2) =ᵐ[volume] fun ξ => r j ξ * (𝓕 f : L2) ξ :=
  (rieszSymbol j).fourier_op f

theorem selfAdjoint_T (i j : Fin 3) : IsSelfAdjoint (T i j) :=
  (hessianSymbol i j).selfAdjoint fun ξ => by simp [hessianSymbol]

theorem norm_T (i j : Fin 3) (f : L2) : ‖T i j f‖ ≤ ‖f‖ :=
  ((hessianSymbol i j).norm_le f).trans_eq (one_mul _)

theorem T_eq_neg_riesz (i j : Fin 3) (f : L2) : T i j f = -(riesz i (riesz j f)) := by
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  rw [map_neg]
  change 𝓕 (T i j f) = -(𝓕 (riesz i (riesz j f)) : L2)
  apply Lp.ext
  filter_upwards [fourier_T i j f,fourier_riesz i (riesz j f),fourier_riesz j f,
    Lp.coeFn_neg (𝓕 (riesz i (riesz j f)) : L2)] with ξ ht hi hj hn
  rw [ht,hn,Pi.neg_apply,hi,hj,r,r,m_factor,Complex.ofReal_mul]
  linear_combination ((ξ i / ‖ξ‖ : ℝ) : ℂ) * ((ξ j / ‖ξ‖ : ℝ) : ℂ) *
    (𝓕 f : L2) ξ * Complex.I_sq

end Curvature.Elliptic.CZ
