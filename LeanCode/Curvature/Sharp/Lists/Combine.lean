import Curvature.Sharp.Lists.Projection

/-!
# Lifting scalar estimates through a finite coefficient array

Use one coordinate at a time. The coefficient sum is an ordinary
finite real number and the scalar bound can be infinite. In
particular, zero coefficients contribute exactly zero.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

namespace Lists

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    (β : ι → κ → η → ℂ)

def cost : ℝ := ∑ a, ∑ b, ∑ c, ‖β a b c‖

theorem cost_nonneg : 0 ≤ cost β := by unfold cost; positivity

theorem cost_eq :
    ENNReal.ofReal (cost β) = ∑ a, ∑ b, ∑ c, ‖β a b c‖ₑ := by
  rw [cost,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  simp only [ofReal_norm]

def pin (c : η) : ℂ →L[ℂ] EuclideanSpace ℂ η :=
  ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.basisFun η ℂ c)

theorem norm_pin (c : η) (v : ℂ) : ‖pin c v‖ = ‖v‖ := by
  rw [pin,ContinuousLinearMap.toSpanSingleton_apply,norm_smul,
    OrthonormalBasis.norm_eq_one,mul_one]

section Assembly

variable {A Z : Type*} [AddCommMonoid Z] [Module ℂ Z]

def combine (embed : η → A → Z) (f : ι → κ → A) : Z :=
  ∑ a, ∑ b, ∑ c, β a b c • embed c (f a b)

omit [Module ℂ Z] in
theorem subadditive {I : Type*} (N : Z → ℝ≥0∞) (h0 : N 0 = 0)
    (ha : ∀ u v, N (u+v) ≤ N u + N v) (s : Finset I) (f : I → Z) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (ha _ _).trans (add_le_add le_rfl ih)

theorem transfer (embed : η → A → Z) (f : ι → κ → A) (n : A → ℝ≥0∞) (N : Z → ℝ≥0∞)
    (h0 : N 0 = 0) (ha : ∀ u v, N (u+v) ≤ N u + N v)
    (he : ∀ c v (z : ℂ), N (z • embed c v) = ‖z‖ₑ * n v)
    {K : ℝ≥0∞} (h : ∀ a b, n (f a b) ≤ K) :
    N (combine β embed f) ≤ ENNReal.ofReal (cost β) * K := by
  rw [cost_eq,combine,Finset.sum_mul]
  refine (subadditive N h0 ha _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul]
  refine (subadditive N h0 ha _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [Finset.sum_mul]
  refine (subadditive N h0 ha _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [he]
  exact mul_le_mul_right (h a b) _

end Assembly

def product (v : EuclideanSpace ℂ ι) (w : EuclideanSpace ℂ κ) : EuclideanSpace ℂ η :=
  combine β (fun c => pin c) (fun a b => v a * w b)

theorem product_apply (v : EuclideanSpace ℂ ι) (w : EuclideanSpace ℂ κ) (c : η) :
    product β v w c = ∑ a, ∑ b, β a b c * v a * w b := by
  classical
  change EuclideanSpace.proj c (product β v w) = _
  have he (d : η) : EuclideanSpace.proj c (EuclideanSpace.basisFun η ℂ d) =
      if c = d then (1:ℂ) else 0 := by
    rw [EuclideanSpace.basisFun_apply]
    exact PiLp.single_apply 2 ℂ d 1 c
  simp only [product,combine,map_sum,map_smul,pin,ContinuousLinearMap.toSpanSingleton_apply,
    he,smul_eq_mul]
  simp [mul_assoc]

theorem product_bound (v : EuclideanSpace ℂ ι) (w : EuclideanSpace ℂ κ) :
    ‖product β v w‖ₑ ≤ ENNReal.ofReal (cost β) * (‖v‖ₑ * ‖w‖ₑ) := by
  refine transfer β (fun c => pin c) (fun a b => v a * w b) (‖·‖ₑ) (‖·‖ₑ)
    enorm_zero enorm_add_le ?_ ?_
  · intro c v z
    simp only [← ofReal_norm,norm_smul,norm_pin,ENNReal.ofReal_mul (norm_nonneg _)]
  · intro a b
    rw [enorm_mul]
    exact mul_le_mul' (enorm_le_iff_norm_le.mpr (PiLp.norm_apply_le v a))
      (enorm_le_iff_norm_le.mpr (PiLp.norm_apply_le w b))

end Lists
end Curvature.Sharp
