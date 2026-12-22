import Curvature.Optical.Massive.Correction.Increment.Bound
import Curvature.Optical.Massive.FaceTraces.Inputs.Four
import Curvature.Optical.Massive.Graph.Perturbation.Coefficients

/-! # The uniform optical coefficients in the increment -/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Increment

open Sharp (X Cutoff)
open Heat.Parameter (Time)
open Sobolev (Gradient)
open CutTrace (Base Pair entry first second source)
open Commutator (connection K)
open FaceTraces.Inputs (fourCost fourCost_nonneg)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {C₀ h η s : ℝ} (H : Face C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹) (χ : Cutoff)
    (t : Time s)

local notation "G" => H.toSetting

theorem lapse_bound :
    Bound ⊤ (fun x => H.n (t,x)) C₀ := by
  have hp := zero_lt_one.trans_le (H.slices t).one
  refine Bound.pointwise (CutTrace.smooth_slice H.n_smooth t.property).continuous.aestronglyMeasurable
    hp.le fun x => ?_
  have he := H.lapse (t,x) (ClosedData.mem t.property)
  rw [Real.norm_of_nonneg ((inv_nonneg.mpr hp.le).trans he.1)]
  exact he.2

include hc in
theorem frame_bound (i j : Pair) : Bound ⊤ (fun x => entry G i j (t,x)) 2 := by
  refine Bound.pointwise (CutTrace.smooth_slice (CutTrace.entry_smooth G i j)
    t.property).continuous.aestronglyMeasurable (by norm_num) fun x => ?_
  let P : Small C₀ h η := ⟨H.slice t,hc⟩
  refine (PiLp.norm_apply_le (H.e t x i) j).trans ?_
  exact le_of_sq_le_sq ((P.frame_column x i).trans (by norm_num)) (by norm_num)

include hc in
theorem connection_bound (i : Pair) : Bound 4 (fun x => connection G i (t,x)) 1 := by
  let P : Small C₀ h η := ⟨H.slice t,hc⟩
  refine ⟨zero_le_one,(CutTrace.smooth_slice (Commutator.connection_smooth G i)
    t.property).continuous.aestronglyMeasurable, ?_⟩
  simp_rw [Commutator.connection_eq]
  exact (Graph.Perturbation.spin_bound P i).trans (ENNReal.ofReal_le_ofReal (by
    linarith only [P.small_le]))

include hc χ in
theorem traces :
    (∀ i j, Bound 4 (fun x => second G H.χ i j (t,x)) (fourCost C₀ * η)) ∧
    (∀ i, Bound 4 (fun x => first G H.zeta i (t,x)) (fourCost C₀ * η)) ∧
    (∀ i, Bound 4 (fun x => first G H.kappaBar i (t,x)) (fourCost C₀ * η)) := by
  have hb := mul_nonneg (fourCost_nonneg (H.slices t).one) (H.slices t).size.1
  obtain ⟨ha,hz,hk⟩ := FaceTraces.Inputs.four H hc χ
  refine ⟨fun i j => ⟨hb,?_,ha t i j⟩,fun i => ⟨hb,?_,hz t i⟩,fun i => ⟨hb,?_,hk t i⟩⟩
  · have hh := (H.second_smooth.clm_apply (H.parallel.smooth i)).clm_apply (H.parallel.smooth j)
    simp only [second,Hodge.Geometry.χ,H.P.χ_apply]
    exact (CutTrace.smooth_slice hh t.property).continuous.aestronglyMeasurable
  · exact (CutTrace.smooth_slice (first_smooth G i) t.property).continuous.aestronglyMeasurable
  · have he := Commutator.smooth_entry G H.kappaBar_smooth Fin.elim0 (fun _ => i)
    simp only [Tensor.oneForm_component] at he
    exact (CutTrace.smooth_slice he t.property).continuous.aestronglyMeasurable

include hc χ in
theorem K_bound (i j : Pair) :
    Bound 4 (fun x => K G i j (t,x)) (C₀ * (fourCost C₀ * η)) := by
  have he := (lapse_bound H t).mul (r := 4) ((traces H hc χ t).1 i j)
  simp only [K,second,Hodge.Geometry.K,Hodge.Geometry.χ,H.P.K_apply,H.P.χ_apply] at he ⊢
  exact he

include hc χ in
theorem source_bound (i : Pair) :
    Bound 2 (fun x => source G i (t,x)) (4 * ((fourCost C₀ * η) * (fourCost C₀ * η))) := by
  obtain ⟨ha,hz,hk⟩ := traces H hc χ t
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have hh (j) := ((ha i j).mul (r := 2) (hz j)).add
    ((ha j j).mul (r := 2) (hk i)) (by norm_num)
  apply (Bound.sum hh (by norm_num)).mono
  exact le_of_eq (by ring)

include hc χ in
theorem residual_bound (i : Pair) :
    Bound 2 (fun x => residual G i (t,x))
      (C₀ * (4 * ((fourCost C₀ * η) * (fourCost C₀ * η)))) := by
  have he (j) := (lapse_bound H t).mul (r := 2) (source_bound H hc χ t j)
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · simpa [residual] using he 1
  simpa [residual] using (he 0).neg

end Curvature.Optical.Massive.Correction.Increment
