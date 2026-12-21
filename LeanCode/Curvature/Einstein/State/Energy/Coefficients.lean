import Curvature.Einstein.State.Energy.Cost

/-!
# Coefficients and their divergence for both time orientations

For `st:fd029-1:normalized-energy`, both the time derivative of A⁰
and the spatial derivatives of the signed matrices pick up exactly
one factor of σ. In the supremum norm this leaves their bounds unchanged.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class indices)
open Reduction (E Op State)

namespace Energy

/-- Bounded representatives used in the L² energy calculation. -/
structure Coefficients (L : Region) (M T σ : ℝ) (G : Field E) where
  a : ℝ → (Domain →ᵇ Op)
  a' : ℝ → (Domain →ᵇ Op)
  b : Fin 3 → ℝ → (Domain →ᵇ Op)
  b' : Fin 3 → ℝ → (Domain →ᵇ Op)
  time : ∀ t ∈ Icc 0 T, ∀ x, a t x = Reduction.A₀ (G (σ*t) x)
  space : ∀ t ∈ Icc 0 T, ∀ j x, b j t x = σ • Reduction.A (G (σ*t) x) j
  cont : ContinuousOn a' (Icc 0 T)
  dt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => a s x) (a' t x) (Icc 0 T) t
  dx : ∀ t ∈ Icc 0 T, ∀ j x, HasLineDerivAt ℝ (b j t) (b' j t x) x (axis j)
  bound : ∀ t ∈ Icc 0 T, ‖Wave.familyCorrection a' b' t‖ ≤ cost L M

variable {K L : Region} {T M σ t : ℝ} {G : Field E} {V : Field State}
    (h : SmoothPath K L T G V) (hV : ∀ τ ∈ Icc (-T) T, size 2 (V τ) ≤ M)

private theorem correction_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : ℝ → W} {b : Fin 3 → ℝ → W}
    (hl : ‖a t‖ ≤ partialCost L M Reduction.A₀ 0)
    (hr : ∀ j, ‖b j t‖ ≤ partialCost L M (fun z => Reduction.A z j) j.succ) :
    ‖Wave.familyCorrection a b t‖ ≤ cost L M := by
  rw [Wave.familyCorrection,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add hl ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hr j))))) (by norm_num)

private theorem signed_continuous {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : ℝ → W} (hσ : σ = -1 ∨ σ = 1) (ha : ContinuousOn a (Icc (-T) T)) :
    ContinuousOn (fun s => σ • a (σ*s)) (Icc 0 T) :=
  (ha.comp (continuous_const.mul continuous_id).continuousOn (maps hσ)).const_smul _

include h

theorem leading_derivative (ht : t ∈ Icc (-T) T) (x : Domain) :
    HasDerivWithinAt (fun s => Reduction.A₀ (G s x))
      (fderiv ℝ Reduction.A₀ (G t x) (Reduction.row 0 (V t x))) (Icc (-T) T) t := by
  have hm := Reduction.region_subset L (show G t x ∈ Reduction.region L from h.values _ ht x)
  have hc := Reduction.A₀_smooth.contDiffAt (Reduction.domain_open.mem_nhds hm)
  exact (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t
    (h.toStatePath.time_derivative ht x)

theorem space_derivative (ht : t ∈ Icc (-T) T) (j : Fin 3) (x : Domain) :
    HasLineDerivAt ℝ (fun y => Reduction.A (G t y) j)
      (fderiv ℝ (fun z => Reduction.A z j) (G t x) (Reduction.row j.succ (V t x))) x (axis j) := by
  have hm := Reduction.region_subset L (show G t x ∈ Reduction.region L from h.values _ ht x)
  have hc := (Reduction.A_smooth j).contDiffAt (Reduction.domain_open.mem_nhds hm)
  rw [← (h.gradient t ht x).2 j]
  exact ((hc.differentiableAt (by simp)).hasFDerivAt.comp x
    (h.gradient t ht x).1.hasFDerivAt).hasLineDerivAt (axis j)

include hV in
set_option maxHeartbeats 350000 in
theorem coefficients (hσ : σ = -1 ∨ σ = 1) : Nonempty (Coefficients L M T σ G) := by
  let I := Icc (-T) T
  have hi : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith [h.time])
  obtain ⟨h₀,h₁,_⟩ := (h.toStatePath.boundedJets h.smooth).reduced h.values
  obtain ⟨a,ha,ha'⟩ := h₀.value
  choose b hb hb' using fun j => (h₁ j).value
  choose c hc hc' using fun j => (h₁ j).bounded (Mixed.unitIndex j)
  have haD (s) (hs : s ∈ I) (x : Domain) :
      derivWithin a I s x =
        fderiv ℝ Reduction.A₀ (G s x) (Reduction.row 0 (V s x)) := by
    have hh := (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt s
      ((ha.differentiableOn (by simp) _ hs).hasDerivWithinAt)
    have hg : HasDerivWithinAt (fun r => a r x)
        (fderiv ℝ Reduction.A₀ (G s x) (Reduction.row 0 (V s x))) I s :=
      (leading_derivative h hs x).congr_of_mem (fun r hr => congrFun (ha' r hr) x) hs
    exact (hh.derivWithin (hi _ hs)).symm.trans (hg.derivWithin (hi _ hs))
  have hcD (s) (hs : s ∈ I) (j : Fin 3) (x : Domain) :
      c j s x = fderiv ℝ (fun z => Reduction.A z j) (G s x) (Reduction.row j.succ (V s x)) := by
    have he := (space_derivative h hs j x).lineDeriv
    have hf := ((h₁ j).smooth _ hs).differentiable (by simp) x
    rw [hc' j s hs,jets,Mixed.derivs_axis,Weighted.coordinateDirections_unit]
    exact (hf.lineDeriv_eq_fderiv (v := axis j)).symm.trans he
  let A := fun s => a (σ*s)
  let A' := fun s => σ • derivWithin a I (σ*s)
  let B := fun j s => σ • b j (σ*s)
  let B' := fun j s => σ • c j (σ*s)
  refine ⟨⟨A,A',B,B',fun _ ht x => congrFun (ha' _ (maps hσ ht)) x,?_,?_,?_,?_,?_⟩⟩
  · intro s hs j x
    exact congrArg (σ • ·) (congrFun (hb' j _ (maps hσ hs)) x)
  · exact signed_continuous (W := Domain →ᵇ Op) (a := derivWithin a I) hσ (ha.continuousOn_derivWithin hi (by simp))
  · intro s hs x
    have hd := ((ha.differentiableOn (by simp)) _ (maps hσ hs)).hasDerivWithinAt
    exact (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt s
      (signed_derivative hσ hd)
  · intro s hs j x
    have hm := maps hσ hs
    have he : ⇑(B j s) = fun y => σ • Reduction.A (G (σ*s) y) j :=
      funext fun y => congrArg (σ • ·) (congrFun (hb' j _ hm) y)
    rw [he,show B' j s x = σ • _ from congrArg (σ • ·) (hcD _ hm j x)]
    exact HasDerivAt.const_smul σ (space_derivative h hm j x)
  · intro s hs
    have hm := maps hσ hs
    have hl : ‖A' s‖ ≤ partialCost L M Reduction.A₀ 0 := by
      unfold A'
      rw [norm_sign hσ]
      apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
      intro x
      rw [haD _ hm]
      exact partial_bound h hV Reduction.A₀_smooth 0 hm x
    have hr (j : Fin 3) : ‖B' j s‖ ≤ partialCost L M (fun z => Reduction.A z j) j.succ := by
      unfold B'
      rw [norm_sign hσ]
      apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
      intro x
      rw [hcD _ hm]
      exact partial_bound h hV (Reduction.A_smooth j) j.succ hm x
    exact correction_bound (a := A') (b := B') hl hr

end Energy
end Curvature.Einstein.Iteration
