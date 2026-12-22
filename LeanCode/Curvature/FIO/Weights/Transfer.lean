import Curvature.FIO.Weights.Comparison

/-!
# Carrying the first-order domain through inversion

Lemma 26.6 (`fio:weights`). The two base bijections agree after
division by one plus the radius. This equality gives a bijection
on the graph with both coordinates of the inverse evaluated by
bounded operators. No radial lower bound on that inverse is used
to establish membership in the domain.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
noncomputable section

namespace Curvature.FIO.Weights
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

structure Extension (J : H →L[ℂ] H) (S : Core →ₗ[ℂ] X₁) where
  lower : ∀ h, ‖h‖ ≤ ‖J h‖
  upper : ∀ h, ‖J h‖ ≤ 2 * ‖h‖
  baseEquiv : H ≃L[ℂ] H
  weightedEquiv : H ≃L[ℂ] H
  agree : ∀ h, baseEquiv (base h) = value (S h)
  weighted_agree : ∀ h, weightedEquiv (weightedCore h) = weight (S h)
  core_radius_error : ∀ h, ‖radius (S h) - J (base (scale h))‖ ≤ 1/4 * ‖base (scale h)‖
  base_error : ∀ x, ‖baseEquiv x - J x‖ ≤ 1/4 * ‖x‖
  weighted_error : ∀ x, ‖weightedEquiv x - J x‖ ≤ 1/2 * ‖x‖

theorem transfer (J : H →L[ℂ] H) (S : Core →ₗ[ℂ] X₁)
    (hJ : Function.Bijective J) (hl : ∀ h, ‖h‖ ≤ ‖J h‖) (hu : ∀ h, ‖J h‖ ≤ 2 * ‖h‖)
    (h₀ : ∀ h, ‖value (S h) - J (base h)‖ ≤ 1/4 * ‖base h‖)
    (h₁ : ∀ h, ‖radius (S h) - J (base (scale h))‖ ≤ 1/4 * ‖base (scale h)‖) :
    Nonempty (Extension J S) := by
  obtain ⟨A,ha,hA⟩ := comparison base (value.toLinearMap.comp S) base_dense J hJ hl
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) h₀
  obtain ⟨B,hb,hB⟩ := comparison weightedCore (weight.toLinearEquiv.toLinearMap.comp S)
    weightedCore_dense J hJ hl (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (weighted_comparison J S h₀ h₁)
  exact ⟨⟨hl,hu,A,B,ha,hb,h₁,hA,hB⟩⟩

namespace Extension

variable {J : H →L[ℂ] H} {S : Core →ₗ[ℂ] X₁} (e : Extension J S)

def firstEquiv : X₁ ≃L[ℂ] X₁ := weight.trans (e.weightedEquiv.trans weight.symm)

theorem first_agree (h : Core) : e.firstEquiv (graph h) = S h := by
  change weight.symm (e.weightedEquiv (weight (graph h))) = _
  rw [weight_core,e.weighted_agree,weight.symm_apply_apply]

theorem carry (x : X₁) : value (e.firstEquiv x) = e.baseEquiv (value x) := by
  refine graph_dense.induction_on x (isClosed_eq (value.continuous.comp e.firstEquiv.continuous)
    (e.baseEquiv.continuous.comp value.continuous)) ?_
  intro h
  rw [e.first_agree,graph_value,e.agree]

theorem carry_inverse (x : X₁) : value (e.firstEquiv.symm x) = e.baseEquiv.symm (value x) := by
  apply e.baseEquiv.injective
  rw [← e.carry,e.firstEquiv.apply_symm_apply,e.baseEquiv.apply_symm_apply]

theorem carries_iff (x : H) :
    e.baseEquiv x ∈ Set.range value ↔ x ∈ Set.range value := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨e.firstEquiv.symm y,by rw [e.carry_inverse,hy,e.baseEquiv.symm_apply_apply]⟩
  rintro ⟨y,rfl⟩
  exact ⟨e.firstEquiv y,e.carry y⟩

theorem bijOn : Set.BijOn e.baseEquiv (Set.range value) (Set.range value) := by
  refine ⟨fun x hx => (e.carries_iff x).mpr hx,e.baseEquiv.injective.injOn,?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨value (e.firstEquiv.symm x),mem_range_self _,by
    rw [e.carry_inverse,e.baseEquiv.apply_symm_apply]⟩

theorem intertwine (x : H) : e.baseEquiv (U x) = U (e.weightedEquiv x) := by
  rw [U_apply,← e.carry,U_apply]
  change value (weight.symm (e.weightedEquiv (weight (weight.symm x)))) = _
  rw [weight.apply_symm_apply]

theorem intertwine_inverse (y : H) :
    e.baseEquiv.symm (U y) = U (e.weightedEquiv.symm y) := by
  apply e.baseEquiv.injective
  rw [e.intertwine,e.baseEquiv.apply_symm_apply,e.weightedEquiv.apply_symm_apply]

theorem inverse_formula (y : X₁) :
    e.baseEquiv.symm (value y) = U (e.weightedEquiv.symm (weight y)) ∧
    radius (e.firstEquiv.symm y) = V (e.weightedEquiv.symm (weight y)) := by
  constructor
  · rw [← e.intertwine_inverse,U_weight]
  rw [V_apply]
  rfl

theorem inverse_of_radius {y z : H} (hy : Radius y z) :
    e.baseEquiv.symm y = U (e.weightedEquiv.symm (y+z)) ∧
    Radius (e.baseEquiv.symm y) (V (e.weightedEquiv.symm (y+z))) := by
  let h : X₁ := ⟨WithLp.toLp 2 (y,z),hy⟩
  have he : e.baseEquiv.symm y = U (e.weightedEquiv.symm (y+z)) := (e.inverse_formula h).1
  exact ⟨he,by rw [he]; exact V_radius _⟩

theorem radius_error (x : X₁) :
    ‖radius (e.firstEquiv x) - J (radius x)‖ ≤ 1/4 * ‖radius x‖ := by
  have hc := (radius.continuous.comp e.firstEquiv.continuous).sub
    (J.continuous.comp radius.continuous)
  refine graph_dense.induction_on x (isClosed_le hc.norm (continuous_const.mul radius.continuous.norm)) ?_
  intro h
  change ‖radius (e.firstEquiv (graph h)) - J (radius (graph h))‖ ≤ _
  rw [e.first_agree,graph_radius]
  exact e.core_radius_error h

theorem base_unique (T : H →L[ℂ] H) (hT : ∀ h, T (base h) = value (S h)) :
    T = e.baseEquiv.toContinuousLinearMap :=
  DFunLike.coe_injective (base_dense.equalizer T.continuous e.baseEquiv.continuous
    (funext fun h => (hT h).trans (e.agree h).symm))

theorem first_unique (T : X₁ →L[ℂ] X₁) (hT : ∀ h, T (graph h) = S h) :
    T = e.firstEquiv.toContinuousLinearMap :=
  DFunLike.coe_injective (graph_dense.equalizer T.continuous e.firstEquiv.continuous
    (funext fun h => (hT h).trans (e.first_agree h).symm))

end Extension
end Curvature.FIO.Weights
