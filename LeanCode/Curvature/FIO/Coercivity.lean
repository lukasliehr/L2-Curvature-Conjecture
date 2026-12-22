import Curvature.FIO.Coercivity.Identification

/-!
# Two-sided estimates on the actual Cauchy rows

Lemma 26.11 (`st:fd028-2:coercivity`). The extensions agree with
both original rows on every annular input. The first-order map and
its inverse restrict the very same base bijection and its inverse.
Its derivative estimates use the weak Cartesian output gradient.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
noncomputable section

namespace Curvature.FIO.Coercivity
open Initial.Inversion (Data Seed values derivatives)
open Parabolic.Graph (Field)

variable {g gbar : Field} {u : Seed} {D : Data g gbar u (3/2)}
    {d : Branch.Data} {τ : ℝ} (a : Hypotheses D d τ)

namespace Hypotheses

theorem inverse_compatible (y : H₁) : value (a.A₁.symm y) = a.A.symm (values y) := by
  apply a.A.injective
  rw [← a.compatible,a.A₁.apply_symm_apply,a.A.apply_symm_apply]

theorem first_iff (h : H) : a.A h ∈ Set.range values ↔ h ∈ Set.range value := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨a.A₁.symm y,by rw [a.inverse_compatible,hy,a.A.symm_apply_apply]⟩
  rintro ⟨x,rfl⟩
  exact ⟨a.A₁ x,a.compatible x⟩

theorem bijOn : Set.BijOn a.A (Set.range value) (Set.range values) := by
  refine ⟨fun h hh => (a.first_iff h).mpr hh,a.A.injective.injOn,?_⟩
  rintro _ ⟨y,rfl⟩
  exact ⟨value (a.A₁.symm y),mem_range_self _,by rw [a.inverse_compatible,a.A.apply_symm_apply]⟩

theorem base_inverse (y : G) : ‖a.A.symm y‖ ≤ 2 * ‖y‖ := by
  have hh := (a.base_bounds (a.A.symm y)).1
  rw [a.A.apply_symm_apply] at hh
  linarith

theorem derivative_inverse (y : H₁) : ‖radius (a.A₁.symm y)‖ ≤ 4 * ‖derivatives y‖ := by
  have hh := (a.derivative_bounds (a.A₁.symm y)).1
  rw [a.A₁.apply_symm_apply] at hh
  linarith

theorem unique (B : H →L[ℂ] G) (hB : Realizes D B) : B = a.A.toContinuousLinearMap :=
  DFunLike.coe_injective (hB.eq a.realizes B.continuous a.A.continuous)

end Hypotheses

include a in
theorem coercivity :
    ∃! A : H →L[ℂ] G, Realizes D A ∧ Function.Bijective A ∧
      Set.BijOn A (Set.range value) (Set.range values) ∧
      (∀ h, 1/2 * ‖h‖ ≤ ‖A h‖ ∧ ‖A h‖ ≤ 3 * ‖h‖) ∧
      ∃ B : X₁ ≃L[ℂ] H₁, (∀ h, values (B h) = A (value h)) ∧
        ∀ h, 1/4 * ‖radius h‖ ≤ ‖derivatives (B h)‖ ∧
          ‖derivatives (B h)‖ ≤ 4 * ‖radius h‖ :=
  ⟨a.A.toContinuousLinearMap,
    ⟨a.realizes,a.A.bijective,a.bijOn,a.base_bounds,a.A₁,a.compatible,a.derivative_bounds⟩,
    fun B hB => a.unique B hB.1⟩

end Curvature.FIO.Coercivity
