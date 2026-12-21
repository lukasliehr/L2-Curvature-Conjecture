import Curvature.Calculus.Implicit
import Curvature.Hilbert.Limits

/-!
# Smooth dependence of contractions on the closed unit ball

For Proposition 20.19 (`sc:parabolic:geometric-reduction`), solve on
the closed ball and use the half-radius bound to apply the implicit
graph lemma strictly inside it. The derivative estimate is local in
the unknown and requires no uniform derivative bound in the parameters.
-/

open Filter Metric Set
open scoped ContDiff NNReal Topology

namespace Curvature.Parabolic

variable {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

omit [NormedSpace ℝ Z] in
private theorem solve_unit {f : Z → Z}
    (hb : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ 1/2)
    (hl : ∀ z, ‖z‖ ≤ 1 → ∀ w, ‖w‖ ≤ 1 → ‖f z - f w‖ ≤ ‖z-w‖ / 4) :
    ∃ x, f x = x ∧ ‖x‖ ≤ 1/2 ∧ ∀ z, ‖z‖ ≤ 1 → f z = z → z = x := by
  let B := closedBall (0 : Z) 1
  have hm (z : Z) : z ∈ B ↔ ‖z‖ ≤ 1 := by simp [B,mem_closedBall]
  let T : B → B := fun z => ⟨f z,(hm _).mpr
    ((hb z ((hm _).mp z.property)).trans (by norm_num))⟩
  let q : ℝ≥0 := ⟨1/4,by norm_num⟩
  have hc : LipschitzWith q T := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    change dist (f z) (f w) ≤ (1/4 : ℝ) * dist (z : Z) w
    rw [dist_eq_norm,dist_eq_norm]
    linarith [hl z ((hm _).mp z.property) w ((hm _).mp w.property)]
  obtain ⟨x,hx,hu,_⟩ := Hilbert.contraction isClosed_closedBall
    ⟨0,mem_closedBall_self zero_le_one⟩ (show q < 1 from (by norm_num : (1/4 : ℝ) < 1)) hc
  have he : f x = x := congrArg Subtype.val hx
  refine ⟨x,he,?_,fun z hz h => congrArg Subtype.val
    (hu ⟨z,(hm _).mpr hz⟩ (Subtype.ext h))⟩
  exact he ▸ hb x ((hm _).mp x.property)

private theorem invertible_block {Ψ : P × Z → Z} {p : P} {x : Z}
    (hd : DifferentiableAt ℝ Ψ (p,x)) (hx : ‖x‖ < 1)
    (hl : ∀ z, ‖z‖ ≤ 1 → ∀ w, ‖w‖ ≤ 1 → ‖Ψ (p,z) - Ψ (p,w)‖ ≤ ‖z-w‖ / 4) :
    ((fderiv ℝ (fun y : P × Z => y.2 - Ψ y) (p,x)).comp
      (ContinuousLinearMap.inr ℝ P Z)).IsInvertible := by
  let A := (fderiv ℝ Ψ (p,x)).comp (ContinuousLinearMap.inr ℝ P Z)
  have hv : HasFDerivAt (fun z => Ψ (p,z)) A x :=
    hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)
  have hn : ‖A‖ ≤ 1/4 := by
    refine hv.le_of_lip' (by norm_num) ?_
    filter_upwards [continuousAt_id.norm.eventually_lt continuousAt_const hx] with z hz
    linarith [hl z hz.le x hx.le]
  let L := ContinuousLinearEquiv.refl ℝ Z
  let D := ContinuousLinearMap.id ℝ Z - A
  have he : L.symm.toContinuousLinearMap.comp (D - L.toContinuousLinearMap) = -A := by
    ext z
    simp [D,L]
  obtain ⟨e,he',_⟩ := Hilbert.local_inverse L D (by rw [he,norm_neg]; linarith)
  refine ⟨e,?_⟩
  change e.toContinuousLinearMap = (fderiv ℝ (Prod.snd - Ψ) (p,x)).comp (ContinuousLinearMap.inr ℝ P Z)
  rw [he',(hasFDerivAt_snd.sub hd.hasFDerivAt).fderiv]
  rfl

/-- Uniform ball bounds imply smoothness of the unique fixed point
on an arbitrary open parameter domain. -/
theorem smooth_fixed [CompleteSpace P] {U : Set P} {Ψ : P × Z → Z}
    (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ Ψ (U ×ˢ univ))
    (hb : ∀ p ∈ U, ∀ z, ‖z‖ ≤ 1 → ‖Ψ (p,z)‖ ≤ 1/2)
    (hl : ∀ p ∈ U, ∀ z, ‖z‖ ≤ 1 → ∀ w, ‖w‖ ≤ 1 → ‖Ψ (p,z) - Ψ (p,w)‖ ≤ ‖z-w‖ / 4) :
    ∃ s : P → Z, ContDiffOn ℝ ∞ s U ∧ ∀ p ∈ U,
      Ψ (p,s p) = s p ∧ ‖s p‖ ≤ 1/2 ∧ ∀ z, ‖z‖ ≤ 1 → Ψ (p,z) = z → z = s p := by
  classical
  have hex (p : P) : ∃ x, p ∈ U → Ψ (p,x) = x ∧ ‖x‖ ≤ 1/2 ∧
      ∀ z, ‖z‖ ≤ 1 → Ψ (p,z) = z → z = x := by
    by_cases hp : p ∈ U
    · obtain ⟨x,hx⟩ := solve_unit (f := fun z => Ψ (p,z)) (hb p hp) (hl p hp)
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose s h using hex
  refine ⟨s,fun p hp => ?_,h⟩
  let F (y : P × Z) := y.2 - Ψ y
  let B := ball (0 : Z) 1
  have hB (z : Z) : z ∈ B ↔ ‖z‖ < 1 := by simp [B,mem_ball]
  have hF : ContDiffOn ℝ ∞ F (U ×ˢ B) :=
    contDiffOn_snd.sub (hs.mono (prod_mono Subset.rfl (subset_univ _)))
  have hx : ‖s p‖ < 1 := (h p hp).2.1.trans_lt (by norm_num)
  have hd := (hs.contDiffAt ((ho.prod isOpen_univ).mem_nhds
    (show (p,s p) ∈ U ×ˢ univ from ⟨hp,mem_univ _⟩))).differentiableAt (by simp)
  have hz : F (p,s p) = 0 := sub_eq_zero.mpr (h p hp).1.symm
  obtain ⟨V,W,g,hV,hpV,_,_,hsub,hg,hc,_,he,_⟩ := Calculus.implicit_graph
    (ho.prod isOpen_ball) hF (by simp) ⟨hp,(hB _).mpr hx⟩ hz
      (invertible_block hd hx (hl p hp))
  refine ((hc.contDiffAt (hV.mem_nhds hpV)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hV.mem_nhds hpV] with q hq
  have hq' := hsub (show (q,g q) ∈ V ×ˢ W from ⟨hq,hg hq⟩)
  have he' : g q - Ψ (q,g q) = 0 := (he q hq _ (hg hq)).mpr rfl
  exact ((h q hq'.1).2.2 (g q) ((hB _).mp hq'.2).le (sub_eq_zero.mp he').symm).symm

end Curvature.Parabolic
