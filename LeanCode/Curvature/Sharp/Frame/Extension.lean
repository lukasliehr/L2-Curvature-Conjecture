import Curvature.Sharp.Frame.Basic

/-!
# Extending a two-sided estimate on a common dense core

Values in the two pivots identify the limits uniquely. No
lower bound on a nonzero norm and no normalization of the
approximation sequence are needed.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Sharp.Frame

variable {P Q U V Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {C : ℝ} [Sub Z] {a : Z → U} {b : Z → V}

omit [CompleteSpace U] in
private theorem extend_one (hc : 0 ≤ C)
    (i : U →L[ℝ] P) (j : V →L[ℝ] Q) (R : P ≃L[ℝ] Q)
    (ha : ∀ u, ∃ z : ℕ → Z, Tendsto (fun n => a (z n)) atTop (𝓝 u))
    (hsa : ∀ x y, a (x-y) = a x - a y) (hsb : ∀ x y, b (x-y) = b x - b y)
    (he : ∀ z, j (b z) = R (i (a z))) (hle : ∀ z, ‖b z‖ ≤ C * ‖a z‖) (u : U) :
    ∃ v, j v = R (i u) ∧ ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨z,hz⟩ := ha u
  have hh : CauchySeq (fun n => b (z n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hp : 0 < C+1 := by positivity
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (ε / (C+1)) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    have hs := hN m hm n hn
    rw [dist_eq_norm,lt_div_iff₀ hp] at hs
    rw [dist_eq_norm,← hsb]
    refine (hle _).trans_lt ?_
    rw [hsa]
    exact lt_of_le_of_lt (by rw [mul_comm]; gcongr; linarith) hs
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hh
  refine ⟨v,tendsto_nhds_unique ((j.continuous.tendsto v).comp hv)
    (((R.continuous.tendsto _).comp ((i.continuous.tendsto u).comp hz)).congr
      (fun n => (he (z n)).symm)),?_⟩
  exact le_of_tendsto_of_tendsto' hv.norm (hz.norm.const_mul C) fun n => hle _

theorem extend_equiv (hc : 0 ≤ C)
    (i : U →L[ℝ] P) (j : V →L[ℝ] Q) (R : P ≃L[ℝ] Q)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (ha : ∀ u, ∃ z : ℕ → Z, Tendsto (fun n => a (z n)) atTop (𝓝 u))
    (hb : ∀ v, ∃ z : ℕ → Z, Tendsto (fun n => b (z n)) atTop (𝓝 v))
    (hsa : ∀ x y, a (x-y) = a x - a y) (hsb : ∀ x y, b (x-y) = b x - b y)
    (he : ∀ z, j (b z) = R (i (a z))) (hle : ∀ z, ‖b z‖ ≤ C * ‖a z‖)
    (hge : ∀ z, ‖a z‖ ≤ C * ‖b z‖) :
    ∃ A : U ≃L[ℝ] V, (∀ u, j (A u) = R (i u)) ∧ (∀ u, ‖A u‖ ≤ C * ‖u‖) ∧
      ∀ v, ‖A.symm v‖ ≤ C * ‖v‖ := by
  choose F hF hf using extend_one hc i j R ha hsa hsb he hle
  have he' (z) : i (a z) = R.symm (j (b z)) := by rw [he,R.symm_apply_apply]
  choose G hG hg using extend_one hc j i R.symm hb hsb hsa he' hge
  let L : U →ₗ[ℝ] V := {
    toFun := F
    map_add' u v := hj (by rw [hF,map_add,map_add,map_add,hF,hF])
    map_smul' t u := hj (by rw [hF,map_smul,map_smul,RingHom.id_apply,map_smul,hF]) }
  let D : V →ₗ[ℝ] U := {
    toFun := G
    map_add' u v := hi (by rw [hG,map_add,map_add,map_add,hG,hG])
    map_smul' t u := hi (by rw [hG,map_smul,map_smul,RingHom.id_apply,map_smul,hG]) }
  let A : U ≃L[ℝ] V := {
    toLinearMap := L
    invFun := G
    left_inv u := hi (by change i (G (F u)) = _; rw [hG,hF,R.symm_apply_apply])
    right_inv v := hj (by change j (F (G v)) = _; rw [hF,hG,R.apply_symm_apply])
    continuous_toFun := (L.mkContinuous C hf).continuous
    continuous_invFun := (D.mkContinuous C hg).continuous }
  exact ⟨A,hF,hf,hg⟩

end Curvature.Sharp.Frame
