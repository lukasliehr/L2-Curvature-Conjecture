import Curvature.Initial.HorizontalCalculus.Embeddings.Component

/-!
# Leaf embeddings for a finite tensor array

Part (P3)(i). The constants include both conversions of Lebesgue
measure and the number of Cartesian components, while the
Sobolev input size is already a sum.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.Norms (count)
open ForcedStrip.Leaf (lpRow hRow hSize ComplexField tensorSize pull MeasurableRow Embeddings)
open PlanarMultipliers (embed)

namespace Component
open Sharp.PlaneSobolev (C)

def fourthCost (r t : ℕ) := total r t * C (1/2)
def dualCost (r t : ℕ) (D : ℝ) := count r t * (D * length r t)
def interpolationCost (r t : ℕ) := total r t ^ 4 * C₄ * length r t ^ 2
def cost (r t : ℕ) := max (fourthCost r t)
  (max (dualCost r t (C (1/2))) (max (dualCost r t embed) (interpolationCost r t)))

variable {C₀ ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C₀ ε d g F w s)
variable {r t : ℕ} (u : ComplexField r t) (hu : MeasurableRow F w s u)

include h hu

theorem dual {p : ℝ≥0∞} (hp : 1 ≤ p) {b D : ℝ} (hd : 0 ≤ D)
    (test : ∀ {f : Plane → ℂ}, MemLp f p volume →
      size b f ≤ ENNReal.ofReal D * eLpNorm f p volume)
    (hf : lpRow F g w s p u < ⊤) :
    hRow F w s b u ≤ ENNReal.ofReal (dualCost r t D) * lpRow F g w s p u := by
  let L := lpRow F g w s p u
  have hc : 0 ≤ count r t := zero_le_one.trans (HorizontalTensor.count_one r t)
  have he (i : Slot r t) :
      size b (pull F w s (u i)) ≤ ENNReal.ofReal D * (ENNReal.ofReal (length r t) * L) := by
    have hl := le h u hp i
    exact (test ⟨hu i,hl.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)⟩).trans
      (mul_le_mul_right hl _)
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,dualCost,ENNReal.ofReal_mul hc,
    ENNReal.ofReal_mul hd,count,ENNReal.ofReal_natCast]
  unfold L
  ring

theorem interpolation (hf : hRow F w s 1 u < ⊤) :
    lpRow F g w s 4 u ^ 4 ≤ ENNReal.ofReal (interpolationCost r t) *
      lpRow F g w s 2 u ^ 2 * hRow F w s 1 u ^ 2 := by
  obtain ⟨i,hi⟩ := upper h u hu (by norm_num : (1:ℝ≥0∞) ≤ 4)
  have hl := le h u (by norm_num : (1:ℝ≥0∞) ≤ 2) i
  have hh := h_le u F w s 1 i
  have ht := fourth_interp (hu i) (hh.trans_lt hf)
  refine (pow_le_pow_left₀ zero_le hi 4).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_right (ht.trans (mul_le_mul'
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hl 2) _)
    (pow_le_pow_left₀ zero_le hh 2))) _).trans_eq ?_
  have h₀ := total_pos r t
  have h₁ := length_pos r t
  have h₂ := zero_lt_one.trans_le C₄_one
  rw [interpolationCost,ENNReal.ofReal_mul (show 0 ≤ total r t ^ 4 * C₄ by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow h₀.le,ENNReal.ofReal_pow h₁.le,mul_pow]
  ring

theorem result {CL : ℝ} (hk : cost r t ≤ CL) : Embeddings CL g F w s u := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (show fourthCost r t ≤ CL ∧ dualCost r t (C (1/2)) ≤ CL ∧
    dualCost r t embed ≤ CL ∧ interpolationCost r t ≤ CL from by simpa [cost] using hk)
  refine ⟨fun hf => ?_,fun _ hf => ?_,fun _ hf => ?_,fun _ hf => ?_⟩
  · obtain ⟨i,hi⟩ := upper h u hu (by norm_num : (1:ℝ≥0∞) ≤ 4)
    have hh := h_le u F w s (1/2) i
    refine hi.trans ((mul_le_mul_right ((fourth_bound (hh.trans_lt hf)).trans
      (mul_le_mul_right hh _)) _).trans ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul (total_pos r t).le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁) _
  · have hp : (1:ℝ≥0∞) ≤ 4/3 := by
      rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num),one_mul]
      norm_num
    exact (dual h u hu hp PlanarMultipliers.four_pos.le negative_half hf).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) _)
  · exact (dual h u hu le_rfl (show 0 ≤ embed from ENNReal.toReal_nonneg)
      negative_three_halves hf).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₃) _)
  · exact (interpolation h u hu hf).trans
      (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₄) _) _)

end Component

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s)

include h in
theorem scalar_sup {CL : ℝ} (hk : 4 * embed ≤ CL) (φ : Ambient → ℂ)
    (hf : hSize F w s (3/2) φ < ⊤) :
    eLpNorm (pull F w s φ) ⊤ (F.chartArea g w s) ≤ ENNReal.ofReal CL * hSize F w s (3/2) φ := by
  refine (to_area h le_top _).trans ((mul_le_mul_right (sup_bound hf) _).trans ?_)
  rw [← mul_assoc,show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hk) _

end Curvature.Initial.HorizontalCalculus
