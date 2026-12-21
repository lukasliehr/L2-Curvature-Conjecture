import Curvature.Registration.BoostDerivatives.Frame

/-!
# Pointwise boost estimates

For `st:fd034-2:boost-derivatives`, the spatial projections of the
other observer have length at most 3/4. The coefficients in each
spatial component estimate are at most one. Taking the square sum
over three components therefore still gives the stated factor two.
-/

open Module Set
open scoped Real
noncomputable section

namespace Curvature.Registration.Boost

open DivCurl

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {g : LinearMap.BilinForm ℝ V} {T : V} {D : V →ₗ[ℝ] V} {a : Dual ℝ V}

/-- The two consequences of the lapse deformation identity. -/
structure NormalDerivative (g : LinearMap.BilinForm ℝ V) (T : V)
    (D : V →ₗ[ℝ] V) (a : Dual ℝ V) : Prop where
  spatial : ∀ X, g (D X) T = 0
  acceleration : ∀ Z, g Z T = 0 → g (D T) Z = a Z

namespace Frame

variable (b : Frame g T) {Y X : V}

theorem projection_bound (hY : g Y Y = -1) (hν : -g Y T ∈ Icc 0 (5/4)) :
    √(g (b.project Y) (b.project Y)) ≤ 3/4 := by
  rw [b.project_sq,hY]
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by norm_num,by nlinarith [hν.1,hν.2]⟩

include b in
theorem scalar_bound (hY : g Y Y = -1) (hν : -g Y T ∈ Icc 0 (5/4))
    (hX : g X X = 1) (hx : g X T = 0) : |g X Y| ≤ 3/4 := by
  have he := b.cauchy hx (b.project_normal Y)
  rw [b.project_pair hx,hX,Real.sqrt_one,one_mul] at he
  exact he.trans (b.projection_bound hY hν)

theorem normal_bound (hD : NormalDerivative g T D a)
    (hY : g Y Y = -1) (hν : -g Y T ∈ Icc 0 (5/4)) :
    |g (D T) Y| ≤ b.length a := by
  rw [← b.project_pair (hD.spatial T) Y,hD.acceleration _ (b.project_normal Y)]
  exact (b.eval (b.project_normal Y) a).trans
    (mul_le_of_le_one_right (b.nonneg _) ((b.projection_bound hY hν).trans (by norm_num)))

theorem tangent_bound (hD : NormalDerivative g T D a)
    (hY : g Y Y = -1) (hν : -g Y T ∈ Icc 0 (5/4))
    (hX : g X X = 1) (hx : g X T = 0) :
    |g (D X) Y| ≤ blockNorm (b.second D) := by
  rw [← b.project_pair (hD.spatial X) Y]
  refine (b.second_eval D hx (b.project_normal Y)).trans
    (mul_le_of_le_one_right (blockNorm_nonneg _) ?_)
  rw [hX,Real.sqrt_one,one_mul]
  exact (b.projection_bound hY hν).trans (by norm_num)

theorem transported_bound (hD : NormalDerivative g T D a)
    (hY : g Y Y = -1) (hν : -g Y T ∈ Icc 0 (5/4)) (ht : |g X T| ≤ 5/4)
    (hx : √(g (b.project X) (b.project X)) ≤ 5/4) :
    |g Y (D X)| ≤ b.length a + blockNorm (b.second D) := by
  let U := b.project Y
  let J := b.project X
  have hu := b.projection_bound hY hν
  have hu' := b.project_normal Y
  have he : g Y (D X) = g (D J) U - g X T * a U := by
    rw [b.symm,← b.project_pair (hD.spatial X) Y]
    change g (D X) U = g (D (X + g X T • T)) U - _
    rw [map_add D,map_smul D,map_add g,map_smul g,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,hD.acceleration _ hu',add_sub_cancel_right]
  rw [he,add_comm]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (b.second_eval D (b.project_normal X) hu').trans
      (mul_le_of_le_one_right (blockNorm_nonneg _)
        ((mul_le_mul hx hu (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)))
  · rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (b.eval hu' a) (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (b.nonneg _)
      ((mul_le_mul ht hu (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num))

theorem length_le {α : Dual ℝ V} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, |α (b.e i)| ≤ C) : b.length α ≤ 2 * C := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [b.length_sq]
  calc
    _ ≤ ∑ _ : Fin 3, C ^ 2 := Finset.sum_le_sum fun i _ =>
      by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
    _ = 3 * C ^ 2 := by simp
    _ ≤ _ := by nlinarith [sq_nonneg C]

end Frame

variable {h : LinearMap.BilinForm ℝ W} {S : W} {D' : W →ₗ[ℝ] W} {a' : Dual ℝ W}
    {L : V →ₗ[ℝ] W} {d : Dual ℝ V}

theorem estimate (b : Frame g T) (c : Frame h S)
    (hD : NormalDerivative g T D a) (hD' : NormalDerivative h S D' a')
    (hl : Function.Surjective L) (hi : ∀ u v, g u v = h (L u) (L v))
    (hd : ∀ X, d X = -(h (L (D X)) S + h (L T) (D' (L X))))
    (hν : -h (L T) S ∈ Icc 0 (5/4)) :
    |d T| ≤ 2 * (b.length a + c.length a' + blockNorm (c.second D')) ∧
    b.length d ≤ 2 * (blockNorm (b.second D) + c.length a' + blockNorm (c.second D')) := by
  obtain ⟨Y,hy⟩ := hl S
  have hY : g Y Y = -1 := by rw [hi,hy,c.unit]
  have hT : h (L T) (L T) = -1 := (hi _ _).symm.trans b.unit
  have hn : -g Y T ∈ Icc 0 (5/4) := by rw [b.symm,hi,hy]; exact hν
  have he (X : V) : |d X| ≤ |g (D X) Y| + |h (L T) (D' (L X))| := by
    rw [hd,abs_neg,hi,hy]
    exact abs_add_le _ _
  have hn' := c.nonneg a'
  have hk := blockNorm_nonneg (c.second D')
  constructor
  · have h₁ : |h (L T) S| ≤ 5/4 := by rw [← abs_neg,abs_of_nonneg hν.1]; exact hν.2
    have h₂ := c.transported_bound hD' hT hν h₁
      ((c.projection_bound hT hν).trans (by norm_num))
    exact (he _).trans ((add_le_add (b.normal_bound hD hY hn) h₂).trans
      (by linarith [b.nonneg a]))
  · refine b.length_le (by have := blockNorm_nonneg (b.second D); positivity) (fun i => ?_)
    have hx : g (b.e i) (b.e i) = 1 := by simp [b.ortho]
    have h₁ : |h (L (b.e i)) S| ≤ 3/4 := by
      rw [← hy,← hi]
      exact b.scalar_bound hY hn hx (b.normal i)
    have h₂ : √(h (c.project (L (b.e i))) (c.project (L (b.e i)))) ≤ 5/4 := by
      rw [c.project_sq,← hi,hx]
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by
        nlinarith [sq_abs (h (L (b.e i)) S),abs_nonneg (h (L (b.e i)) S)]⟩
    rw [add_assoc]
    exact (he _).trans (add_le_add (b.tangent_bound hD hY hn hx (b.normal i))
      (c.transported_bound hD' hT hν (h₁.trans (by norm_num)) h₂))

end Curvature.Registration.Boost
