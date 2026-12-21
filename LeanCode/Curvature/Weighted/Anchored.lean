import Curvature.Weighted.Anchored.Potential

/-!
# Weighted harmonic coordinates from their gradients

For `st:fd204-1:anchored-correction`, the constants are fixed before
the metric is supplied. Subtract the three values at zero, add the
squared estimates on the gradient columns, then apply the weighted
pointwise bound in the Frobenius norm.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Anchored

open Sobolev (axis)
open RicciCoordinates (Mat part)
open Harmonic.MetricChange (jac)
open Extension.Ball.Density (D₁)

def HarmonicCoordinates (q : X → Mat 3) (v : X → X) : Prop :=
  ∀ i : Fin 3, ∀ x : X,
    (∑ a, part a (fun y => ∑ b, q y a b * part b (fun z : X => z i + v z i) y) x) = 0

variable {q : X → Mat 3} {u : Fin 3 → X → ℝ}

theorem corrected_harmonic (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (he : ∀ i, Harmonic.Finish.Column q i (u i)) :
    HarmonicCoordinates q (Harmonic.Finish.correction u) := by
  intro i x
  change (∑ a, part a (fun y =>
    (euclideanOperator (q y) (D₁ (fun x => Harmonic.Finish.corrected u x i) y)) a) x) = 0
  rw [Harmonic.Finish.corrected_gradient hu i]
  exact he i x

theorem row_entry (hu : ∀ i, ContDiff ℝ ∞ (u i)) (x : X) (i j : Fin 3) :
    jac (Harmonic.Finish.correction u) x i j = D₁ (u i) x j := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
  have he : L ∘ Harmonic.Finish.correction u = fun z => u i z - u i 0 := rfl
  have hd := (L.hasFDerivAt.comp x
    ((Harmonic.Finish.correction_smooth hu).differentiable (by simp) x).hasFDerivAt).fderiv
  rw [he,fderiv_sub_const] at hd
  exact DFunLike.congr_fun hd.symm (axis j)

theorem rows_mem (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hm : ∀ i, MemA (D₁ (u i))) :
    MemA (jac (Harmonic.Finish.correction u)) := by
  rw [mat_mem]
  simp only [row_entry hu]
  exact fun i => vec_mem.mp (hm i)

theorem rows_estimate (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hm : ∀ i, MemA (D₁ (u i)))
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ i, size (D₁ (u i)) ≤ B) :
    size (jac (Harmonic.Finish.correction u)) ≤ Real.sqrt 3 * B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mat_sq (rows_mem hu hm),mul_pow,Real.sq_sqrt (by norm_num)]
  simp only [row_entry hu]
  calc
    _ ≤ ∑ _ : Fin 3, B ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← vec_sq (hm i)]
      exact pow_le_pow_left₀ (size_nonneg _) (h i) _
    _ = _ := by simp

local instance : InnerProductSpace ℝ (Mat 3) := Harmonic.InteriorHessian.frobeniusInner 3

theorem correction (hq : ContDiff ℝ ∞ q) (hs : ∀ x, (q x).IsSymm) (hp : MemA (q-1))
    (ht : size (q-1) ≤ τ) :
    ∃ v : X → X, ContDiff ℝ ∞ v ∧ v 0 = 0 ∧ MemA (jac v) ∧
      (∀ x, ‖jac v x‖ ≤ 1/4) ∧ HarmonicCoordinates q v ∧
      size (jac v) + (⨆ x, ‖jac v x‖) ≤ Cstar * size (q-1) := by
  choose u hu hm hb he using potential hq hs hp ht
  let v := Harmonic.Finish.correction u
  have hv := Harmonic.Finish.correction_smooth hu
  have hr : MemA (jac v) := rows_mem hu hm
  have hh : size (jac v) ≤ Real.sqrt 3 * (2 * 18 * size (q-1)) :=
    rows_estimate hu hm (mul_nonneg (by norm_num) (size_nonneg _)) hb
  have hc : Continuous (jac v) := Harmonic.MetricChange.matrixOf.continuous.comp
    (hv.continuous_fderiv (by simp))
  have hsup (x) : ‖jac v x‖ ≤ M * size (jac v) := sup_bound hr hc x
  have hM := M_pos
  refine ⟨v,hv,Harmonic.Finish.correction_zero u,hr,fun x => ?_,corrected_harmonic hu he,?_⟩
  · apply (hsup x).trans
    apply (mul_le_mul_of_nonneg_left hh hM.le).trans
    rw [show M * (Real.sqrt 3 * (2 * 18 * size (q-1))) =
      2 * Real.sqrt 3 * M * 18 * size (q-1) by ring]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans derivative_small
  · calc
      _ ≤ size (jac v) + M * size (jac v) := add_le_add_right (ciSup_le hsup) _
      _ = (1 + M) * size (jac v) := by ring
      _ ≤ (1 + M) * (Real.sqrt 3 * (2 * 18 * size (q-1))) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by unfold Cstar; ring

/-- The smallness assumption can be expressed with the extended norm,
provided the weak derivatives used in that norm exist. -/
theorem anchored_correction :
    ∃ τ C : ℝ, 0 < τ ∧ 0 < C ∧ ∀ q : X → Mat 3,
      ContDiff ℝ ∞ q → (∀ x, (q x).IsSymm) →
      weightedNorm ⊤ 2 (-1/2) (q-1) ≤ ENNReal.ofReal τ →
      ∃ v : X → X, ContDiff ℝ ∞ v ∧ v 0 = 0 ∧ MemA (jac v) ∧
        (∀ x, ‖jac v x‖ ≤ 1/4) ∧ HarmonicCoordinates q v ∧
        size (jac v) + (⨆ x, ‖jac v x‖) ≤ C * size (q-1) := by
  refine ⟨τ,Cstar,τ_pos,Cstar_pos,fun q hq hs ht => ?_⟩
  have hc : ContDiff ℝ ∞ (q-1) := hq.sub contDiff_const
  have hm : MemA (q-1) :=
    ⟨classical_localSobolev
      (hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn,
      ht.trans_lt ENNReal.ofReal_lt_top⟩
  exact correction hq hs hm ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq
    (ENNReal.toReal_ofReal τ_pos.le))

end Curvature.Weighted.Anchored
