import Curvature.Optical.Volterra
import Curvature.Optical.Flow.Maximality

/-!
# The local linear equation for a parallel section

Lemma 75.7 (`st:fm109-2:frames`). The closed interval version admits
an initial value anywhere on the interval. This also handles a time
endpoint using its within-interval derivative.
-/

open Filter Set Curvature.CurveIntegral Curvature.Optical
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Parallel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → F →L[ℝ] F} {a b s : ℝ}

/-- The linear ODE in local coordinates. No dimension assumption is
needed for a single curve in a complete model fibre. -/
theorem linear_solution [CompleteSpace F] (hab : a < b)
    (hA : ContDiffOn ℝ ∞ A (Icc a b)) (hs : s ∈ Icc a b) (v : F) :
    ∃ c : ℝ → F, c s = v ∧ ContDiffOn ℝ ∞ c (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt c (-(A t (c t))) (Icc a b) t := by
  let B : Path a b (F →L[ℝ] F) := ⟨fun t => -A t, hA.continuousOn.neg.restrict⟩
  let t₀ : Icc a b := ⟨s, hs⟩
  obtain ⟨u, ⟨hu, hd, _⟩, _⟩ := volterra_solution hab t₀ B 0 v
  have he (t : ℝ) (ht : t ∈ Icc a b) : extend hab.le B t = -A t :=
    extend_coe hab.le B ⟨t, ht⟩
  have hB := hA.neg.congr he
  have hz : ContDiffOn ℝ ∞ (extend hab.le (0 : Path a b F)) (Icc a b) := contDiffOn_const
  refine ⟨extend hab.le u, (extend_coe hab.le u t₀).trans hu,
    (volterra_regular hab hd).2 hB hz, ?_⟩
  intro t ht
  have h := hd ⟨t, ht⟩
  change HasDerivWithinAt _ ((-A t) (u ⟨t, ht⟩) + 0) _ _ at h
  rw [neg_apply, add_zero, ← extend_coe hab.le u ⟨t, ht⟩] at h
  exact h

/-- If the coefficient extends smoothly through a cap, the parallel
solution on the closed interval is the restriction of one open trajectory. -/
theorem linear_extension [FiniteDimensional ℝ F] {O : Set ℝ} (hO : IsOpen O)
    (hA : ContDiffOn ℝ ∞ A O) (hI : Icc a b ⊆ O) (hs : s ∈ Icc a b)
    {c : ℝ → F} (hc : ∀ t ∈ Icc a b, HasDerivWithinAt c (-(A t (c t))) (Icc a b) t) :
    ∃ (J : Set ℝ) (u : ℝ → F), IsOpen J ∧ Icc a b ⊆ J ∧ EqOn u c (Icc a b) ∧
      ContDiffOn ℝ ∞ u J ∧ ∀ t ∈ J, HasDerivAt u (-(A t (u t))) t := by
  let U := O ×ˢ (univ : Set F)
  let V : ℝ × F → F := fun p => -(A p.1 p.2)
  have ho : IsOpen U := hO.prod isOpen_univ
  have hv : ContDiffOn ℝ ∞ V U :=
    ((hA.comp contDiffOn_fst (fun _ hx => hx.1)).clm_apply contDiffOn_snd).neg
  have he : Solution U V (Icc a b) c :=
    ⟨⟨s, hs⟩, ordConnected_Icc, fun t ht => (hc t ht).continuousWithinAt,
      fun t ht => ⟨hI ht, trivial⟩, fun _ => hc⟩
  obtain ⟨hj, _, hm⟩ := maximal_solution ho (spatialRegular_of_smooth ho hv) le_top
    (he.graph s hs)
  obtain ⟨hij, heq⟩ := hm.extendsAll he hs rfl
  exact ⟨_, _, hj, hij, heq, hm.solution.smooth_on_open hj hv,
    fun t ht => (hm.solution.hasDerivWithinAt t ht).hasDerivAt (hj.mem_nhds ht)⟩

end Curvature.Parallel
