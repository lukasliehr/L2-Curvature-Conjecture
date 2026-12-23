import Curvature.Geometry.Bianchi
import Curvature.Geometry.Observer
import Curvature.DivCurl.Components.Norm

/-!
# Curvature against the pair `(T,N)`

Lemma `st:improve2:TN`. With `ℓ = T + σN` and `ℓ' = T - σN` a tensor which is antisymmetric in the
first pair satisfies `R(T,N,·,·) = -(σ/2) R(ℓ,ℓ',·,·)`. The vector ℓ' has Euclidean length `√2`, so
Cauchy–Schwarz in the second slot bounds the array of `R(T,N,·,·)` by `|R·ℓ|/√2`.
-/

open Module
noncomputable section

namespace Curvature.ProductSlab.NormalPair

open DivCurl (arrayNorm)
open Observer (LorentzFrame)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
    {e : Basis (Fin 4) ℝ V} (R : MultilinearMap ℝ (fun _ : Fin 4 => V) ℝ) {σ : ℝ}

/-- The dependence of `R(a,b,c,d)` on the vector b. -/
def second (a c d : V) : V →ₗ[ℝ] ℝ := R.toLinearMap ![a,0,c,d] 1

theorem second_apply (a b c d : V) : second R a c d b = R ![a,b,c,d] := by
  refine congrArg R (funext fun i => ?_)
  fin_cases i <;> rfl

variable (hR : ∀ a b c d, R ![a,b,c,d] = -R ![b,a,c,d])
include hR

/-- The value on `(T,N)` in terms of the two null vectors. -/
theorem pair_eq (hσ : σ = 1 ∨ σ = -1) (T N X Y : V) :
    R ![T,N,X,Y] = -(σ/2) * R ![T + σ • N,T - σ • N,X,Y] := by
  have h₀ (a : V) : R ![a,a,X,Y] = 0 := by linarith [hR a a X Y]
  have h₁ (a : V) : R ![a,T - σ • N,X,Y] = R ![a,T,X,Y] - σ * R ![a,N,X,Y] := by
    rw [← second_apply,map_sub,map_smul,second_apply,second_apply,smul_eq_mul]
  have h₂ (b : V) : R ![T + σ • N,b,X,Y] = R ![T,b,X,Y] + σ * R ![N,b,X,Y] := by
    rw [hR,← second_apply,map_add,map_smul,second_apply,second_apply,smul_eq_mul,hR b T,hR b N]
    ring
  rw [h₁,h₂,h₂,h₀,h₀,hR N T]
  rcases hσ with rfl | rfl <;> ring

/-- The array of `R(T,N,·,·)` is bounded by the array of `R(ℓ,·,·,·)` over all ordered entries. -/
theorem pair_le (he : LorentzFrame B e 0) {N : V} (hN : B N N = 1) (hT : B (e 0) N = 0)
    (hσ : σ = 1 ∨ σ = -1) :
    arrayNorm (fun a : Fin 4 × Fin 4 => R ![e 0,N,e a.1,e a.2]) ≤
      1/√2 * arrayNorm (fun a : Fin 4 × Fin 4 × Fin 4 =>
        R ![e 0 + σ • N,e a.1,e a.2.1,e a.2.2]) := by
  let v : Fin 4 → ℝ := fun i => e.repr N i
  have hv : N = ∑ i, v i • e i := (e.sum_repr N).symm
  have h₀ : v 0 = 0 := by
    rw [hv,map_sum] at hT
    simpa [he 0,Fin.sum_univ_four] using hT
  have h₁ : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
    have h : B N N = ∑ i, ∑ k, v i * (v k * B (e i) (e k)) := by
      conv_lhs => rw [hv]
      simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hN] at h
    simp only [he _ _,Fin.sum_univ_four] at h
    simp [h₀] at h
    linarith
  have hσ' : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let w : Fin 4 → ℝ := fun i => (if i = 0 then 1 else 0) - σ * v i
  have hw : e 0 - σ • N = ∑ i, w i • e i := by
    simp only [w,sub_smul,Finset.sum_sub_distrib,ite_smul,one_smul,zero_smul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_smul,← Finset.smul_sum,← hv]
  have hw' : ∑ i, w i ^ 2 = 2 := by
    simp only [w,Fin.sum_univ_four,h₀]
    simp
    linear_combination σ^2 * h₁ + hσ'
  have hp (c d : Fin 4) : R ![e 0,N,e c,e d] ^ 2 ≤
      2⁻¹ * ∑ b, R ![e 0 + σ • N,e b,e c,e d] ^ 2 := by
    have h₂ : R ![e 0 + σ • N,e 0 - σ • N,e c,e d] =
        ∑ b, w b * R ![e 0 + σ • N,e b,e c,e d] := by
      rw [← second_apply,hw,map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [map_smul,second_apply,smul_eq_mul]
    have h₃ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w
      fun b => R ![e 0 + σ • N,e b,e c,e d]
    rw [hw'] at h₃
    rw [pair_eq R hR hσ,h₂,mul_pow]
    have h₄ : (-(σ/2)) ^ 2 = 4⁻¹ := by linear_combination hσ'/4
    rw [h₄]
    linarith
  have hs : ∑ a : Fin 4 × Fin 4, R ![e 0,N,e a.1,e a.2] ^ 2 ≤
      2⁻¹ * ∑ a : Fin 4 × Fin 4 × Fin 4, R ![e 0 + σ • N,e a.1,e a.2.1,e a.2.2] ^ 2 := by
    rw [Fintype.sum_prod_type (f := fun a : Fin 4 × Fin 4 × Fin 4 => _),Finset.sum_comm,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hp a.1 a.2
  have h₅ : (1/√2 : ℝ) = √(2⁻¹) := by rw [Real.sqrt_inv,one_div]
  rw [arrayNorm,arrayNorm,h₅,← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt hs

end Curvature.ProductSlab.NormalPair
