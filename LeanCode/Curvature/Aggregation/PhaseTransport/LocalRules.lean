import Curvature.Aggregation.PhaseTransport.Derivative
import Curvature.Aggregation.PhaseTransport.Slots

/-!
# Differentiation rules at one point

For the energy identity of Lemma `st:aggregation:phase`. The metric rule and the product rule for
an evaluation of a tensor hold at a point as soon as the chart components are differentiable there.
An antisymmetric matrix in one slot is orthogonal to a tensor without components in the direction
where the antisymmetry fails.
-/

open Filter MeasureTheory Metric Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PhaseTransport

open Angular (Space Sphere ChartPlane)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.ClosedData (coords)
open Optical.Slab (side coord)
open Function (update)

section Cancellation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {r : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι]

/-- An antisymmetric matrix in one slot is orthogonal to a tensor without components at `o`. -/
theorem antisymm_slot {o : ι} {f : (Fin r → ι) → F} (hf : ∀ I, (∃ i, I i = o) → f I = 0)
    {A : ι → ι → ℝ} (hA : ∀ a c, a ≠ o → c ≠ o → A a c = -A c a) (i : Fin r) :
    ∑ I, ∑ c, A (I i) c * inner ℝ (f I) (f (update I i c)) = 0 := by
  have h1 (I : Fin r → ι) (c : ι) : A c (I i) * inner ℝ (f (update I i c)) (f I) =
      -(A (I i) c * inner ℝ (f I) (f (update I i c))) := by
    by_cases h2 : I i = o
    · rw [hf I ⟨i,h2⟩]
      simp
    by_cases h3 : c = o
    · rw [hf (update I i c) ⟨i,by rw [Function.update_self,h3]⟩]
      simp
    rw [hA _ _ h2 h3,real_inner_comm]
    ring
  let σ : (Fin r → ι) × ι → (Fin r → ι) × ι := fun x => (update x.1 i x.2,x.1 i)
  have hσ : Function.Involutive σ := fun x => by
    simp only [σ,Function.update_idem,Function.update_self,Function.update_eq_self]
  have h2 := Equiv.sum_comp (Function.Involutive.toPerm σ hσ)
    (fun x : (Fin r → ι) × ι => A (x.1 i) x.2 * inner ℝ (f x.1) (f (update x.1 i x.2)))
  have h3 (x : (Fin r → ι) × ι) : A ((σ x).1 i) (σ x).2 *
      inner ℝ (f (σ x).1) (f (update (σ x).1 i (σ x).2)) =
        -(A (x.1 i) x.2 * inner ℝ (f x.1) (f (update x.1 i x.2))) := by
    rw [← h1]
    simp only [σ,Function.update_idem,Function.update_self,Function.update_eq_self]
  simp only [Function.Involutive.coe_toPerm,h3,Finset.sum_neg_distrib,Fintype.sum_prod_type] at h2
  linarith

end Cancellation

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} {r : ℕ} {p : ℝ × M}

section Local

variable (hp : p.1 ∈ J.carrier)

variable (D) in
/-- The covariant derivative from the derivative of the chart components. -/
def frameD (p : ℝ × M) (Y : ℝ × E) (Y' : ℝ × E →L[ℝ] ℝ × E) (X : ℝ × E) : ℝ × E :=
  Y' X + D.ΓIn (preferred p) (coords (preferred p) p) X Y

include hp in
/-- The metric rule at one point for fields which are differentiable there. -/
theorem metric_rule_at {Y Z : ℝ × M → ℝ × E} {Y' Z' : ℝ × E →L[ℝ] ℝ × E}
    (hY : HasFDerivWithinAt (rep (preferred p) Y) Y' (side J.carrier E) (coords (preferred p) p))
    (hZ : HasFDerivWithinAt (rep (preferred p) Z) Z' (side J.carrier E) (coords (preferred p) p))
    {c : ℝ} (hc : ∀ᶠ z in 𝓝[side J.carrier E] coords (preferred p) p,
      D.metricIn (preferred p) z (rep (preferred p) Y z) (rep (preferred p) Z z) = c)
    (hc' : D.metric p (Y p) (Z p) = c) (X : ℝ × E) :
    D.metric p (frameD D p (Y p) Y' X) (Z p) + D.metric p (Y p) (frameD D p (Z p) Z' X) = 0 := by
  have hχ := preferred_atlas (E := E) p
  have hz := point_region (E := E) hp
  have hu := side_point J E (z := coords (preferred (E := E) p) p) hp
  set χ := preferred (E := E) p
  set z := coords χ p
  let S := D.chart hχ (isOpen_univ (X := ℝ))
  have hq : (z,(0:ℝ)) ∈ S.R := ⟨hz,mem_univ _⟩
  have h4 : HasFDerivWithinAt (D.metricIn χ) (fderivWithin ℝ (D.metricIn χ) (side J.carrier E) z)
      (side J.carrier E) z := Patch.Smooth.hasD S.smooth_metric hq
  have h5 (U V : ℝ × E) : fderivWithin ℝ (D.metricIn χ) (side J.carrier E) z X U V =
      D.metricIn χ z (D.ΓIn χ z X U) V + D.metricIn χ z U (D.ΓIn χ z X V) :=
    LocalMetric.compatible_const hq X U V
  have h11 : rep χ Y z = Y p := rep_preferred _ p
  have h12 : rep χ Z z = Z p := rep_preferred _ p
  have h13 : D.metricIn χ z = D.metric p := metricIn_preferred p
  have h6 := (h4.clm_apply hY).clm_apply hZ
  have h7 : HasFDerivWithinAt (fun w => D.metricIn χ w (rep χ Y w) (rep χ Z w))
      (0 : ℝ × E →L[ℝ] ℝ) (side J.carrier E) z :=
    (hasFDerivWithinAt_const c z _).congr_of_eventuallyEq hc (by rw [h11,h12,h13,hc'])
  have h8 : D.metricIn χ z (rep χ Y z) (Z' X) + (D.metricIn χ z (Y' X) (rep χ Z z) +
      fderivWithin ℝ (D.metricIn χ) (side J.carrier E) z X (rep χ Y z) (rep χ Z z)) = 0 :=
    DFunLike.congr_fun (hu.eq h6 h7) X
  rw [h5,h11,h12,h13] at h8
  rw [frameD,frameD,map_add,map_add,add_apply,← h8]
  ring

include hp in
/-- The derivative of an evaluation of a complex tensor field on moving vectors. -/
theorem eval_rule_at {U : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℂ} {L : ℝ × E →L[ℝ] (ℝ × E) [×r]→L[ℝ] ℂ}
    (hU : HasFDerivWithinAt (repC (preferred p) U) L (side J.carrier E) (coords (preferred p) p))
    {Y : Fin r → ℝ × M → ℝ × E} {Y' : Fin r → ℝ × E →L[ℝ] ℝ × E}
    (hY : ∀ i, HasFDerivWithinAt (rep (preferred p) (Y i)) (Y' i) (side J.carrier E)
      (coords (preferred p) p)) :
    ∃ A : ℝ × E →L[ℝ] ℂ, HasFDerivWithinAt (fun z => repC (preferred p) U z
      fun i => rep (preferred p) (Y i) z) A (side J.carrier E) (coords (preferred p) p) ∧
      ∀ X, A X = covC D p U X (fun i => Y i p) +
        ∑ i, U p (update (fun i => Y i p) i (frameD D p (Y i p) (Y' i) X)) := by
  refine ⟨_,hU.continuousMultilinearMap_apply hY,fun X => ?_⟩
  simp only [repC_preferred,rep_preferred]
  rw [covC_eq hU hp X,sub_apply,slotSum_apply]
  simp only [frameD,ContinuousMultilinearMap.map_update_add,Finset.sum_add_distrib]
  simp only [add_apply,ContinuousLinearMap.comp_apply,sum_apply,
    ContinuousMultilinearMap.apply_apply,ContinuousMultilinearMap.toContinuousLinearMap_apply]
  ring

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The components of a complex tensor field on vector fields. -/
theorem repC_eval {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {z : ℝ × E}
    (hz : z.2 ∈ χ.target) (U : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℂ) (Y : Fin r → ℝ × M → ℝ × E) :
    repC χ U z (fun i => rep χ (Y i) z) = coord χ (fun q => U q fun i => Y i q) z :=
  (Complex.ext (coord_eval (T := fun q => reT (U q)) hχ hz)
    (coord_eval (T := fun q => imT (U q)) hχ hz)).symm

end Local

end Curvature.Aggregation.PhaseTransport
