import Curvature.Strategy.Provisional.Straightening

/-!
# Decay of the null lapse

For `st:a28-optical-prefix:tails`. On the annulus `A_j` the metric and the momentum differ from `I`
and `σω` by at most `δ_j`. Hence `w = pᵀg⁻¹p` differs from one by at most `5Λδ_j`, and
`b = w^{-1/2}` tends to one, uniformly in the time, the sign and the angle.
-/

open Filter Finset Set
open scoped Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Strategy.Provisional.Tails

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical.NormalData (Sign)
open Sobolev (axis)

/-- The Cauchy inequality for a form in terms of its Cartesian entries. -/
theorem form_le_entries (F : Chart.Form Space) (v w : Space) :
    |F v w| ≤ ‖entries F‖ * (‖v‖ * ‖w‖) := by
  have h₁ : F v w = ∑ a : Fin 3 × Fin 3, entries F a * (v a.1 * w a.2) := by
    have hv (v : Space) : v = ∑ i, v i • axis i := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr]
      rfl
    conv_lhs => rw [hv v,hv w]
    rw [Fintype.sum_prod_type]
    simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change w j * (v i * F (axis i) (axis j)) = F (axis i) (axis j) * (v i * w j)
    ring
  have h₂ : ∑ a : Fin 3 × Fin 3, (v a.1 * w a.2)^2 = (‖v‖ * ‖w‖)^2 := by
    rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
      Finset.sum_mul_sum,Fintype.sum_prod_type]
    simp only [mul_pow]
  refine abs_le_of_sq_le_sq ?_ (by positivity) |>.trans_eq rfl
  rw [h₁,mul_pow,← h₂,EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Preparation p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S Λ : ℝ}
    {T : TransportedDatum S} (E : ExteriorData P D hs Λ T)

/-- The number `pᵀg⁻¹p` is close to one on the annuli. -/
theorem slope_defect {j : ℕ} (hj : E.J ≤ j) (hδ : E.δ j ≤ 1/2) {t : ℝ} (ht : t ∈ Icc 0 S)
    {x : Space} (hx : x ∈ annulus j) (σ : Sign) (θ : Sphere) :
    |T.momentum σ (t,x) θ (T.raised σ (t,x) θ) - 1| ≤ 5*Λ*E.δ j := by
  let q := column T σ θ t x
  let r : Space := T.raised σ (t,x) θ
  let F : Chart.Form Space := T.slab.slice (t,x) - (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)
  have hΛ := E.one_le
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  have h₀ := E.zeroth j hj t ht x hx σ θ
  have he : entries F = metricEntries T t x - entries (innerSL ℝ) := by
    ext a
    rfl
  have hF : ‖entries F‖ ≤ E.δ j := he ▸ (le_add_of_nonneg_right (norm_nonneg _)).trans h₀
  have hq : ‖q - σ.val • θ.val‖ ≤ E.δ j := (le_add_of_nonneg_left (norm_nonneg _)).trans h₀
  have hm := (E.column_mem hj hδ ht hx σ θ).2
  have hp (w : Space) : T.slab.h t x r w = ⟪q,w⟫ :=
    (T.slice_pair_raised (p := (t,x)) ht w).trans (column_inner T σ θ t x w)
  have hr : ‖r‖ ≤ Λ * ‖q‖ := by
    have h₁ := (E.comparison t ht x r).1
    rw [hp r] at h₁
    have h₂ := h₁.trans (real_inner_le_norm q r)
    rcases (norm_nonneg r).eq_or_lt with h | h
    · rw [← h]
      positivity
    · rw [inv_mul_le_iff₀ hΛ₀,sq,← mul_assoc] at h₂
      exact le_of_mul_le_mul_right h₂ h
  have h₁ : ⟪q,r⟫ - 1 = (‖q‖^2 - 1) - F r q := by
    change _ = _ - (T.slab.h t x r q - ⟪r,q⟫)
    rw [hp q,real_inner_self_eq_norm_sq,real_inner_comm r q]
    ring
  have h₂ : |F r q| ≤ 9/4*Λ*E.δ j := by
    have hδ₀ := E.δ_nonneg j hj
    refine (form_le_entries F r q).trans ((mul_le_mul hF (mul_le_mul_of_nonneg_right hr
      (norm_nonneg _)) (by positivity) hδ₀).trans ?_)
    have h₃ : ‖q‖^2 ≤ 9/4 := by nlinarith [norm_nonneg q]
    calc E.δ j * (Λ * ‖q‖ * ‖q‖) = Λ * E.δ j * ‖q‖^2 := by ring
      _ ≤ Λ * E.δ j * (9/4) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = 9/4*Λ*E.δ j := by ring
  have h₃ : |‖q‖^2 - 1| ≤ 5/2*E.δ j := by
    have hu : ‖σ.val • θ.val‖ = 1 := by
      rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs]
      exact TransportedDatum.sign_abs σ
    have k := (abs_norm_sub_norm_le q (σ.val • θ.val)).trans hq
    rw [hu] at k
    rw [show ‖q‖^2 - 1 = (‖q‖+1)*(‖q‖-1) by ring,abs_mul,abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) k (abs_nonneg _) (by norm_num)
  rw [show T.momentum σ (t,x) θ (T.raised σ (t,x) θ) = ⟪q,r⟫ from column_inner T σ θ t x r,h₁]
  refine (abs_sub _ _).trans ((add_le_add h₃ h₂).trans ?_)
  linarith [mul_le_mul_of_nonneg_right hΛ (E.δ_nonneg j hj),E.δ_nonneg j hj]

include E in
/-- The null lapse tends to one at spatial infinity, uniformly in the time, sign and angle. -/
theorem lapse_decay {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S,
    ∀ x : Space, R ≤ ‖x‖ → |T.b σ (t,x) θ - 1| ≤ ε := by
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le E.one_le
  obtain ⟨η,hη,hc⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_rpow_const 1 (-(1/2) : ℝ) (.inl one_ne_zero)) ε hε
  have hl : Tendsto (fun j => 5*Λ*E.δ j) atTop (𝓝 0) := by
    simpa using E.tendsto.const_mul (5*Λ)
  obtain ⟨J₁,hJ₁⟩ := eventually_atTop.mp ((hl.eventually (eventually_lt_nhds hη)).and
    (E.tendsto.eventually (eventually_le_nhds one_half_pos)))
  refine ⟨2^(max E.J J₁),fun σ θ t ht x hx => ?_⟩
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near ((one_le_pow₀ one_le_two).trans hx) one_lt_two
  have hj : max E.J J₁ ≤ j :=
    Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp (hx.trans_lt h₂))
  obtain ⟨k₁,k₂⟩ := hJ₁ j ((le_max_right _ _).trans hj)
  have h := hc (x := T.momentum σ (t,x) θ (T.raised σ (t,x) θ)) (by
    rw [Real.dist_eq]
    exact (slope_defect E ((le_max_left _ _).trans hj) k₂ ht ⟨h₁,h₂.le⟩ σ θ).trans_lt k₁)
  rw [Real.dist_eq,Real.one_rpow] at h
  exact h.le

end Curvature.Strategy.Provisional.Tails
