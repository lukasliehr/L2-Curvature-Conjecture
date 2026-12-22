import Curvature.Optical.Massive.Graph.Neumann
import Curvature.Optical.Massive.Continuous.Strong

/-!
# Simultaneous perturbation on two nested component spaces

Perturb the identity on the pivot and a more regular space.
The two inverses agree under the inclusion. Strong continuity
is needed only at the pivot.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

variable {E Y F I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [TopologicalSpace I]

structure Correction (U : E →L[ℂ] E) where
  e : E ≃L[ℂ] E
  apply : ∀ x, e x = x - U x
  inverse : ‖e.symm.toContinuousLinearMap‖ ≤ 2
  forward : ‖e.toContinuousLinearMap‖ ≤ 3/2

namespace Correction

variable {U : E →L[ℂ] E}

omit [CompleteSpace E] in
theorem solve (N : Correction U) (x : E) : N.e.symm x = x + U (N.e.symm x) := by
  have he := N.apply (N.e.symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  exact (sub_eq_iff_eq_add.mp he.symm)

omit [CompleteSpace E] in
theorem estimate (N : Correction U) (x : E) : ‖N.e.symm x‖ ≤ 2 * ‖x‖ :=
  N.e.symm.toContinuousLinearMap.le_of_opNorm_le N.inverse x

def of_bound (h : ‖U‖ ≤ 1/2) : Correction U :=
  let he := neumann_half (LinearIsometryEquiv.refl ℂ E) (-U)
    (by rw [norm_neg]; exact h)
  ⟨he.choose,fun x => (he.choose_spec.1 x).trans (sub_eq_add_neg x (U x)).symm,
    he.choose_spec.2.1,he.choose_spec.2.2⟩

omit [CompleteSpace E] [CompleteSpace Y] in
theorem regular (U : E →L[ℂ] E) (J : Y →L[ℂ] E) (hj : Function.Injective J)
    (hu : ∀ v, ∃ w, J w = U (J v) ∧ ‖w‖ ≤ 1/2 * ‖v‖) :
    ∃ B : Y →L[ℂ] Y, ‖B‖ ≤ 1/2 ∧ ∀ v, J (B v) = U (J v) := by
  choose b he hn using hu
  let L : Y →ₗ[ℂ] Y := {
    toFun := b
    map_add' u v := hj (by simp only [he,map_add])
    map_smul' c v := hj (by simp only [he,map_smul,RingHom.id_apply]) }
  exact ⟨L.mkContinuous _ hn,L.mkContinuous_norm_le (by norm_num) hn,he⟩

omit [CompleteSpace E] in
theorem compatible (N : Correction U) (J : Y →L[ℂ] E) (hj : Function.Injective J)
    (hu : ∀ v, ∃ w, J w = U (J v) ∧ ‖w‖ ≤ 1/2 * ‖v‖) (x : Y) :
    ∃ y, J y = N.e.symm (J x) ∧ ‖y‖ ≤ 2 * ‖x‖ := by
  obtain ⟨B,hB,he⟩ := regular U J hj hu
  let R := of_bound hB
  refine ⟨R.e.symm x,?_,R.estimate x⟩
  apply N.e.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,N.apply,← he,← map_sub,← R.apply,
    ContinuousLinearEquiv.apply_symm_apply]

omit [CompleteSpace E] in
theorem strong {A : I → E →L[ℂ] E} (N : ∀ i, Correction (A i))
    (h : ∀ x, Continuous (fun t => A t x)) :
    Strong (fun t => (N t).e.symm.toContinuousLinearMap) 2 := by
  refine Strong.inverse (U := fun t => (N t).e) (C := 3/2) ?_ (by norm_num)
    (fun t => (N t).inverse)
  refine ⟨by norm_num,fun t => (N t).forward,fun x => ?_⟩
  simp only [ContinuousLinearEquiv.coe_coe,fun t => (N t).apply x]
  exact continuous_const.sub (h x)

end Correction
end Curvature.Optical.Massive.FaceTraces
