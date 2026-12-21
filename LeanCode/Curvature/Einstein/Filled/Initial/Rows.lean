import Curvature.Einstein.Filled.Initial.Data

/-!
# Weighted first derivatives of all uncorrected rows

For Lemma 27.54 the time row takes one derivative of k and the
spatial rows take two derivatives of h minus the identity. Both
then carry exactly one power of w. Summing the ordered rows
retains both copies of a mixed second derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Einstein.Filled.Datum

open Sobolev (axis S₃ classicalGradient)
open Weighted (MemWeighted MemSobolev weightedNorm unweightedNorm weight degree vol)
open Iteration (Domain size)
open CanonicalSlab (initial initialMetric inputSize)
open CanonicalSlab.State (raw_estimate rawFactor rawFactor_nonneg)
open Extension.Ball.Density (D₁)
open EndWaves.Transfer (Bound)
open EndWaves.Slab (raw pad raw_space)
open Mixed (derivs unitIndex)
open Reduction (State)

variable {Λ : ℝ} {h k : ConstraintFields.Field} (d : Datum Λ h k)

private theorem pad_bound : ∃ B : ℝ, 0 < B ∧ ∀ x, ‖pad x‖ ≤ B * ‖x‖ :=
  ContinuousLinearMap.bound pad

def rowCost := pad_bound.choose

theorem rowCost_pos : 0 < rowCost := pad_bound.choose_spec.1

include d

theorem row_linear (i : Fin 4) (j : Fin 3) :
    ∃ (α : Weighted.Index) (f : ConstraintFields.Field),
      Bound 2 (weight • derivs axis α f) (N h k) ∧
        ∀ x, Reduction.row i ((weight • classicalGradient (raw h k)) x j) =
          pad ((weight • derivs axis α f) x) := by
  have he (f : ConstraintFields.Field)
      (hs : ContDiff ℝ ∞ f) (hi : Reduction.row i ∘ raw h k = pad ∘ f)
      (x : Domain) :
      Reduction.row i ((weight • classicalGradient (raw h k)) x j) =
        pad (weight x • fderiv ℝ f x (axis j)) := by
    have hh := DFunLike.congr_fun
      (((Reduction.row i).hasFDerivAt.comp x
        ((EndWaves.Slab.raw_smooth d.patch).differentiable (by simp) x).hasFDerivAt).fderiv)
      (axis j)
    rw [hi,(pad.hasFDerivAt.comp x ((hs.differentiable (by simp) x).hasFDerivAt)).fderiv] at hh
    change Reduction.row i (weight x • fderiv ℝ (raw h k) x (axis j)) = _
    rw [map_smul,map_smul]
    exact congrArg (weight x • ·) hh.symm
  cases i using Fin.cases with
  | zero =>
    have hs := contDiffOn_univ.mp d.patch.smooth_second
    refine ⟨unitIndex j,k,(Bound.spatial hs d.second (by simp) (by
      norm_num [Weighted.exponent])).mono (second_le _ _),fun x => ?_⟩
    rw [Mixed.derivs_axis,Weighted.coordinateDirections_unit]
    exact he k hs (funext fun _ => Iteration.initialState_time _ _ _) x
  | succ i =>
    have hs := d.smooth_deviation
    refine ⟨unitIndex i + unitIndex j,deviation h,
      (Bound.spatial hs d.weighted (by simp) (by norm_num [Weighted.exponent])).mono
        (metric_le _ _),fun x => ?_⟩
    let f := derivs axis (unitIndex i) (deviation h)
    have hi : Reduction.row i.succ ∘ raw h k = pad ∘ f := by
      rw [raw_space d.patch]
      unfold f
      rw [Mixed.derivs_axis,Weighted.coordinateDirections_unit,← first_deviation h]
      rfl
    rw [Pi.smul_apply',Pi.smul_apply',Mixed.derivs_step axis hs.contDiffOn isOpen_univ
      (unitIndex i) j (mem_univ x)]
    exact he f (Iteration.Commutator.smooth_jet hs _) hi x

theorem row_weighted (i : Fin 4) (j : Fin 3) :
    Bound 2 (fun x => Reduction.row i ((weight • classicalGradient (raw h k)) x j))
      (rowCost * N h k) := by
  obtain ⟨α,f,hb,he⟩ := d.row_linear i j
  rw [funext he]
  exact hb.linear pad rowCost_pos.le pad_bound.choose_spec.2

theorem weighted_raw :
    Bound 2 (weight • classicalGradient (raw h k)) (3 * (4 * (rowCost * N h k))) := by
  apply Bound.gradient _ (by norm_num)
  intro j
  have hm := Bound.finite_sum (fun i => (d.row_weighted i j).norm)
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [Fintype.card_fin,Nat.cast_ofNat] at hm
  let G := weight • classicalGradient (raw h k)
  have hc : Continuous G := Weighted.weight_smooth.continuous.smul
    (Sobolev.classicalGradient_continuous ((EndWaves.Slab.raw_smooth d.patch).of_le (by simp)))
  have ha : Continuous (fun x => G x j) := (PiLp.proj (𝕜 := ℝ) 2
    (fun _ : Fin 3 => State) j).continuous.comp hc
  refine hm.dominate ha.aestronglyMeasurable fun x => ?_
  apply le_trans _ (Real.le_norm_self _)
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [Reduction.norm_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

theorem raw_sobolev : MemSobolev ⊤ 2 (raw h k) ∧
    size 2 (raw h k) ≤ rawFactor 2 * N h k := by
  obtain ⟨hm,hb⟩ := raw_estimate d.patch d.gradient d.velocity
  exact ⟨hm,hb.trans (mul_le_mul_of_nonneg_left (input_le _ _) (rawFactor_nonneg 2))⟩

theorem raw_three : Bound 3 (raw h k)
    (Weighted.euclideanConstant.toReal * (rawFactor 2 * N h k)) := by
  obtain ⟨hm,hb⟩ := d.raw_sobolev
  exact (Bound.six_three (hm.lower_order (by norm_num))
    ((ENNReal.toReal_mono hm.2.ne (Extension.Classical.Boundary.unweighted_mono _ _
      (by norm_num : 1 ≤ (2:ℕ)))).trans hb)).2

theorem raw_six : Bound 6 (weight • raw h k)
    (S₃ * (3 * (4 * (rowCost * N h k)) + rawFactor 2 * N h k)) :=
  Bound.weighted_six (EndWaves.Slab.raw_smooth d.patch)
    ((Bound.unweighted d.raw_sobolev.1).mono d.raw_sobolev.2) d.weighted_raw

end Curvature.Einstein.Filled.Datum
