import Curvature.FIO.Coercivity.Cosine

/-!
# Scalar coordinate identities at both orders

Lemma 26.11 (`st:fd028-2:coercivity`). A single sign gives the
scalar transform F, the differentiated position P and four error
amplitudes. The coordinate relation is written with the cosine
multipliers, so it only involves L² classes. The construction from
the physical hypotheses is given separately.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ComplexConjugate
noncomputable section

namespace Curvature.FIO.Coercivity
open Initial.Inversion (Band Dstar)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


structure Error (c : ℝ) where
  map : Dstar →ₗ[ℂ] Scalar
  derivative : Dstar → Scalar
  radial : ∀ f, Radial (map f) (derivative f)
  small : ∀ f, ‖map f‖ ≤ c * ‖f.val‖
  small₁ : ∀ f, ‖derivative f‖ ≤ c * ‖(r f).val‖

structure Model (τ : ℝ) where
  nonneg : 0 ≤ τ
  F : Scalar →L[ℂ] Scalar
  bijective : Function.Bijective F
  comparison : ∀ f, 3/4 * ‖f‖^2 ≤ ‖F f‖^2 ∧ ‖F f‖^2 ≤ 5/4 * ‖f‖^2
  P : Dstar →ₗ[ℂ] Scalar
  radial : ∀ f : Dstar, Radial (F f.val) (P (r f))
  E : Fin 3 → Error τ
  L : Error (τ + 1/16)
  coordinate : ∀ j f, cosine j (P f) = F (angle j f).val + (E j).map f

namespace Model
variable {τ : ℝ} (a : Model τ)

def coreF : Dstar →ₗ[ℂ] Scalar := a.F.toLinearMap.comp Dstar.subtype

def Ein : Dstar →ₗ[ℂ] Scalar := ∑ j, (a.E j).map.comp (angle j)

def Eout : Dstar →ₗ[ℂ] Scalar := ∑ j, (cosine j).toLinearMap.comp (a.E j).map

def Ein₁ (f : Dstar) : Scalar := ∑ j, (a.E j).derivative (angle j f)
def Eout₁ (f : Dstar) : Scalar := ∑ j, cosine j ((a.E j).derivative f)

theorem Ein_apply (f : Dstar) : a.Ein f = ∑ j, (a.E j).map (angle j f) := by
  rw [Ein,LinearMap.sum_apply]
  rfl

theorem Eout_apply (f : Dstar) : a.Eout f = ∑ j, cosine j ((a.E j).map f) := by
  rw [Eout,LinearMap.sum_apply]
  rfl

theorem Ein_radial (f : Dstar) : Radial (a.Ein f) (a.Ein₁ f) := by
  rw [Ein_apply,Ein₁]
  exact Radial.sum fun j => (a.E j).radial _

theorem Eout_radial (f : Dstar) : Radial (a.Eout f) (a.Eout₁ f) := by
  rw [Eout_apply,Eout₁]
  exact Radial.sum fun j => cosine_radial j ((a.E j).radial f)

private theorem sum_bound {v : Fin 3 → Scalar} {c : ℝ} (h : ∀ j, ‖v j‖ ≤ τ * c) :
    ‖∑ j, v j‖ ≤ 3 * τ * c := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun j _ => h j)).trans_eq ?_)
  simp [mul_assoc]

theorem Ein_bound (f : Dstar) : ‖a.Ein f‖ ≤ 3 * τ * ‖f.val‖ := by
  rw [Ein_apply]
  exact sum_bound fun j => ((a.E j).small _).trans
    (mul_le_mul_of_nonneg_left (angle_le _ _) a.nonneg)

theorem Eout_bound (f : Dstar) : ‖a.Eout f‖ ≤ 3 * τ * ‖f.val‖ := by
  rw [Eout_apply]
  exact sum_bound fun j => (cosine_le j _).trans ((a.E j).small f)

theorem Ein₁_bound (f : Dstar) : ‖a.Ein₁ f‖ ≤ 3 * τ * ‖(r f).val‖ := by
  refine sum_bound fun j => ((a.E j).small₁ (angle j f)).trans ?_
  rw [← angle_r]
  exact mul_le_mul_of_nonneg_left (angle_le _ _) a.nonneg

theorem Eout₁_bound (f : Dstar) : ‖a.Eout₁ f‖ ≤ 3 * τ * ‖(r f).val‖ :=
  sum_bound fun j => (cosine_le j _).trans ((a.E j).small₁ f)

theorem F_bound (f : Scalar) : ‖a.F f‖ ≤ √(5/4) * ‖f‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/4)]
  exact (a.comparison f).2

theorem P_bound (f : Dstar) : ‖a.P f‖ ≤ √3 * (√(5/4) + τ) * ‖f.val‖ := by
  have hn := a.nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [← cosine_norm,mul_assoc,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have he (j) : ‖cosine j (a.P f)‖ ≤ (√(5/4) + τ) * ‖f.val‖ := by
    rw [a.coordinate,add_mul]
    exact (norm_add_le ..).trans (add_le_add ((a.F_bound _).trans
      (mul_le_mul_of_nonneg_left (angle_le j f) (by positivity))) ((a.E j).small f))
  refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (he j) 2).trans_eq ?_
  simp

end Model
end Curvature.FIO.Coercivity
