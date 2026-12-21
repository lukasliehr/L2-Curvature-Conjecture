import Curvature.Einstein.EndWaves.Slab.Initial

/-!
# Size of the uncorrected canonical rows

For Lemma 27.51 (`st:fm029-10:canonical-state`) work at a single
prescribed order. No integrability of the undifferentiated metric enters.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Einstein.CanonicalSlab

open ConstraintFields (Field Patch)
open Iteration (size)
open Extension.Ball.Density (D₁)
open Weighted (MemSobolev)
open EndWaves.Slab (raw pad raw_space)

def inputSize (r : ℕ) (h k : Field) := size r (D₁ h) + size r k

theorem inputSize_nonneg (r : ℕ) (h k : Field) : 0 ≤ inputSize r h k :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

namespace State
open Weighted (JetIndex unweightedNorm)
open Iteration.Commutator (smooth_jet jet_linear)
open Sobolev (axis)

variable {r : ℕ} {h k : Field} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {u : SpatialVector → V}

theorem collect (hs : ContDiff ℝ ∞ u) {A : ℝ} (ha : 0 ≤ A)
    (C : JetIndex r → ℝ) (hc : ∀ α, 0 ≤ C α)
    (hb : ∀ α : JetIndex r, eLpNorm (Mixed.derivs axis α.val u) 2 volume ≤
      ENNReal.ofReal (C α * A)) :
    MemSobolev ⊤ r u ∧ size r u ≤ (∑ α, C α) * A := by
  have hm : ContDiffOn ℝ r u (⊤ : Weighted.Region) :=
    (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl r)).contDiffOn
  have h : unweightedNorm ⊤ r u ≤ ENNReal.ofReal ((∑ α, C α) * A) := by
    apply Weighted.le_of_sq_eNorm
    rw [(weak_jets hm).2.2.2,Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg
      (fun α _ => mul_nonneg (hc α) ha)]
    refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => zero_le))
    refine Finset.sum_le_sum fun α _ => pow_le_pow_left₀ zero_le ?_ 2
    rw [← Mixed.derivs_axis,Weighted.vol_top]
    exact hb α
  exact ⟨⟨(weak_jets hm).1,h.trans_lt ENNReal.ofReal_lt_top⟩,
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Finset.sum_nonneg fun α _ => hc α) ha) h⟩

private theorem linear (hs : ContDiff ℝ ∞ u) (hm : MemSobolev ⊤ r u)
    (T : V →L[ℝ] Reduction.E) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖T x‖ ≤ B * ‖x‖) (α : JetIndex r) :
    eLpNorm (Mixed.derivs axis α.val (T ∘ u)) 2 volume ≤ ENNReal.ofReal (B * size r u) := by
  letI := FiniteDimensional.complete ℝ V
  have h := weak_jets ((hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl r)).contDiffOn
    (s := (⊤ : Weighted.Region)))
  rw [jet_linear hs,ENNReal.ofReal_mul hB,size,
    ENNReal.ofReal_toReal hm.2.ne]
  refine le_trans (b := eLpNorm (B • Mixed.derivs axis α.val u) 2 volume)
    (eLpNorm_mono fun x => ?_) ?_
  · simp only [Function.comp_apply,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hB]
    exact hb _
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg hB,Mixed.derivs_axis,← Weighted.vol_top,
    ← eLpNorm_congr_ae (h.2.1 α).2.2]
  exact mul_le_mul_right (Weighted.partial_le_unweightedNorm _ _
    (Weighted.mem_indices.mp α.property)) _

private theorem pad_bound : ∃ B : ℝ, 0 < B ∧ ∀ x, ‖pad x‖ ≤ B * ‖x‖ :=
  ContinuousLinearMap.bound pad

private def cost := pad_bound.choose

private theorem cost_nonneg : 0 ≤ cost := pad_bound.choose_spec.1.le

private theorem raw_component (hp : Patch univ h k)
    (hh : MemSobolev ⊤ r (D₁ h)) (hk : MemSobolev ⊤ r k)
    (α : JetIndex r) (i : Fin 4) :
    eLpNorm (Mixed.derivs axis α.val (Reduction.row i ∘ raw h k)) 2 volume ≤
      ENNReal.ofReal (cost * inputSize r h k) := by
  have h₀ : 0 ≤ size r k := ENNReal.toReal_nonneg
  have h₁ : 0 ≤ size r (D₁ h) := ENNReal.toReal_nonneg
  cases i using Fin.cases with
  | zero =>
    have he : Reduction.row 0 ∘ raw h k = pad ∘ k :=
      funext fun _ => Iteration.initialState_time _ _ _
    rw [he]
    exact (linear (contDiffOn_univ.mp hp.smooth_second) hk pad cost_nonneg pad_bound.choose_spec.2 α).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left h₁) cost_nonneg))
  | succ i =>
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Mat 3) i
    have hs : ContDiff ℝ ∞ (D₁ h) :=
      contDiffOn_univ.mp (Weighted.ExteriorCutoff.D₁_smooth
        (Ω := ⊤) hp.smooth_metric)
    rw [raw_space hp]
    have hn (v) : ‖pad.comp P v‖ ≤ cost * ‖v‖ :=
      (pad_bound.choose_spec.2 (P v)).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) cost_nonneg)
    exact (linear hs hh (pad.comp P) cost_nonneg hn α).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₀) cost_nonneg))

def rawFactor (r : ℕ) := ∑ _α : JetIndex r, ∑ _i : Fin 4, cost

theorem rawFactor_nonneg (r : ℕ) : 0 ≤ rawFactor r := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => cost_nonneg

theorem raw_estimate (hp : Patch univ h k)
    (hh : MemSobolev ⊤ r (D₁ h)) (hk : MemSobolev ⊤ r k) :
    MemSobolev ⊤ r (raw h k) ∧ size r (raw h k) ≤ rawFactor r * inputSize r h k := by
  refine collect (EndWaves.Slab.raw_smooth hp) (inputSize_nonneg _ _ _)
    (fun _ => ∑ _i : Fin 4, cost) (fun _ => Finset.sum_nonneg fun _ _ => cost_nonneg) fun α => ?_
  let v := Mixed.derivs axis α.val (raw h k)
  have hc : Continuous v := (smooth_jet (EndWaves.Slab.raw_smooth hp) α.val).continuous
  let w (i) (x) := ‖Reduction.row i (v x)‖
  have hw (i) : Continuous (w i) := ((Reduction.row i).continuous.comp hc).norm
  refine le_trans (b := eLpNorm (∑ i, w i) 2 volume) (eLpNorm_mono fun x => ?_)
    ((eLpNorm_sum_le (fun i _ => (hw i).aestronglyMeasurable) (by norm_num)).trans ?_)
  · change ‖v x‖ ≤ _
    rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [Reduction.norm_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  · rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => mul_nonneg cost_nonneg (inputSize_nonneg _ _ _))]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := raw_component hp hh hk α i
    rw [jet_linear (EndWaves.Slab.raw_smooth hp)] at hi
    exact (eLpNorm_norm (Reduction.row i ∘ v)).trans_le hi

end State
end Curvature.Einstein.CanonicalSlab
