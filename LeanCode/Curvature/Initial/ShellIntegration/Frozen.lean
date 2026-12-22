import Curvature.Initial.ShellIntegration.Sector
import Curvature.Initial.ShellIntegration.Freezing
import Curvature.Measure.Holder

/-!
# L² norm of the frozen coefficient

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). Interpolate
the sector supremum estimate and the given scalar estimate. Pair
the resulting fourth norm with that of the divergence at the
center. Summing the pieces uses the square-sum bound for the
partition and packing at its own width.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.Initial.ShellIntegration
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport Phase A1 Width Fine Partitions extended pair)
open Inversion (Seed Sign Amplitude p)
open Bounds (D Bounded)
open Parabolic.Graph (Field)
open Differentiate (unit unit_apply normalization partialX)
open ScalarSigns (timesRadius timesRadius_ae)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


private theorem interpolate {F : Space → ℂ} {B K L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hSup : ∀ x, ‖F x‖ ≤ B) (h₂ : extended F ≤ ENNReal.ofReal K) (he : B*K = L^2) :
    eLpNorm F 4 volume ≤ ENNReal.ofReal L := by
  have hh : eLpNorm F 4 volume ^ 4 = ∫⁻ x, ‖F x‖ₑ ^ 4 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := F) (μ := volume) (p := 4) (by norm_num)
  apply (ENNReal.pow_le_pow_left_iff (by decide : (4:ℕ) ≠ 0)).mp
  rw [hh]
  calc
    _ ≤ ENNReal.ofReal B ^ 2 * extended F ^ 2 := by
      rw [extended,RadialPlancherel.square,← lintegral_const_mul' _ _
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      apply lintegral_mono
      intro x
      dsimp only
      rw [show (4:ℕ) = 2+2 from rfl,pow_add]
      exact mul_le_mul_left (ENNReal.pow_le_pow_left
        (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hSup x))) _
    _ ≤ ENNReal.ofReal B ^ 2 * ENNReal.ofReal K ^ 2 :=
      mul_le_mul_right (ENNReal.pow_le_pow_left h₂) _
    _ = _ := by
      rw [← mul_pow,← ENNReal.ofReal_mul hB,he,ENNReal.ofReal_pow hL,← pow_mul]

def frozenCost (A C : ℝ) := 4 * A * √(sectorCost C * A)

theorem frozenCost_nonneg {A : ℝ} (hA : 0 ≤ A) (C : ℝ) : 0 ≤ frozenCost A C := by
  unfold frozenCost
  positivity

namespace Data
variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {σ : Sign}
    {b : Amplitude} {A V Λ : ℝ} {h : Width} {C : ℝ} (H : Data a σ b A V Λ)

include H

theorem scalar_four (hC : 0 ≤ C) (Q : Fine C h) (i : Q.Z) {f : D} (hf : Shell Λ f) :
    eLpNorm (a.M σ (Q.eta.cut i f)) 4 volume ≤
      ENNReal.ofReal (√(sectorCost C * A) * Λ^(3/4:ℝ) * √h.val * ‖(Q.eta.cut i f).val‖) := by
  have hp := h.property.1
  have hl := H.Λ_pos
  have hk := sectorCost_nonneg hC
  have ha := H.A_pos
  have h₂ := H.scalar _ (hf.cut Q i)
  rw [← ofReal_norm,← ENNReal.ofReal_mul ha.le] at h₂
  refine interpolate (by positivity) (by positivity)
    (scalar_sector a σ hC hl Q i hf) h₂ ?_
  have he : (Λ^(3/4:ℝ))^2 = Λ^(3/2:ℝ) := by
    rw [← Real.rpow_mul_natCast hl.le,show (3:ℝ)/4 * ↑(2:ℕ) = 3/2 by norm_num]
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hp.le,he]
  ring

theorem frozen_piece (hC : 0 ≤ C) (Q : Fine C h) (i : Q.Z) {f : D} (hf : Shell Λ f) :
    eLpNorm (fun x => divergence a σ b (x,i.val) * a.M σ (Q.eta.cut i f) x) 2 volume ≤
      ENNReal.ofReal (A * V * (√(sectorCost C * A) * Λ^(3/4:ℝ) * √h.val) *
        ‖(Q.eta.cut i f).val‖) := by
  have hp := H.pos
  have ha := H.A_pos
  have hm : Measurable (fun x => divergence a σ b (x,i.val)) :=
    H.div_bound.measurable.comp (measurable_id.prodMk measurable_const)
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  refine (eLpNorm_le_mul_of_ae_le_mul (p := 4) (q := 4) hm.aestronglyMeasurable
    (H.scalar_mem (hf.cut Q i)).1 zero_le_one (.of_forall fun x => ?_)).trans ?_
  · simp only [norm_mul,one_mul,le_refl]
  rw [ENNReal.ofReal_one,one_mul]
  refine (mul_le_mul' (H.fourth i.val) (H.scalar_four hC Q i hf)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),mul_assoc (A*V)]

theorem frozen_norm (hC : 0 ≤ C) (Q : Fine C h) {f : D} (hf : Shell Λ f) :
    extended (frozenOutput Q a σ (divergence a σ b) f) ≤
      ENNReal.ofReal (A * V * (√(sectorCost C * A) * Λ^(3/4:ℝ) * √h.val) *
        (4 / h.val * ‖f.val‖)) := by
  let G (i : Q.Z) (x : Space) := divergence a σ b (x,i.val) * a.M σ (Q.eta.cut i f) x
  have hm (i : Q.Z) : AEStronglyMeasurable (G i) volume :=
    (H.div_bound.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.mul
      (H.scalar_mem (hf.cut Q i)).1
  have he : frozenOutput Q a σ (divergence a σ b) f = ∑ i, G i :=
    funext fun x => (Finset.sum_apply x Finset.univ G).symm
  have hp := h.property.1
  have hl := H.Λ_pos
  have ha := H.A_pos
  have hv := H.pos
  rw [he,extended]
  refine (eLpNorm_sum_le (fun i _ => hm i) (by norm_num)).trans
    ((Finset.sum_le_sum (fun i _ => H.frozen_piece hC Q i hf)).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (cut_sum Q f) (by positivity))

end Data
end Curvature.Initial.ShellIntegration
