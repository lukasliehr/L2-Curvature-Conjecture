import Curvature.Initial.PhysicalTransfer.Representatives
import Curvature.Initial.PhysicalTransfer.Auxiliary
import Curvature.Initial.PhysicalTransfer.Inverse

/-!
# Size of the physical metric input

Corollary 65.2 (`st:physical-metric:word-transfer:normalized`).
Use the physical inverse and the auxiliary metric in the same
normalized chart. The cutoff threshold and both size witnesses
are fixed before the input. The estimate also covers size zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.PhysicalTransfer
open Extension.Classical (X Sym eSym Matrix3 matrixField Choices Setup)
open Parabolic.Graph (Field)
open Sobolev (classicalGradient Gradient gradient_norm_sq axis S₃)
open Inversion (G defect n₀ n₁ N δ)
open Annulus (CutoffInput Parameters)
open Weighted (unweightedNorm weightedNorm)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Annulus.Preparation (sup)

def constant (C T : ℝ) :=
  1 + 9 * (3*C + interpolation * (4*√2*T + C))

theorem constant_one {C T : ℝ} (hC : 1 ≤ C) (hT : 0 < T) : 1 ≤ constant C T := by
  have hc := zero_lt_one.trans_le hC
  have hi := interpolation_pos
  unfold constant
  exact le_add_of_nonneg_right (by positivity)

theorem collect {C T : ℝ} (hC : 1 ≤ C) (hT : 0 < T) (ε : ℝ≥0∞) :
    let A := ENNReal.ofReal C * ε
    let B := ENNReal.ofReal (√2) * (ENNReal.ofReal T * ε)
    let I := ENNReal.ofReal interpolation
    9 * (2*A) + 9 * (4 * (I*B)) + (9*A + 9*(I*A)) ≤ ENNReal.ofReal (constant C T) * ε := by
  have hc := zero_lt_one.trans_le hC
  have hi := interpolation_pos
  dsimp only
  rw [constant,ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),ENNReal.ofReal_mul hi.le,
    ENNReal.ofReal_add (by positivity) hc.le,ENNReal.ofReal_mul (show 0 ≤ 4*√2 by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),add_mul,one_mul]
  simp only [ENNReal.ofReal_ofNat]
  refine le_trans (le_of_eq ?_) le_add_self
  ring

variable {c : Choices} {S : Setup c} {p : Parameters S}

/-- The displayed coefficient for any fixed witnesses of the
normalized-data theorem. The order-two input size is definitionally
the original, unweighted square-sum size. -/
theorem normalized_bound (D : CutoffInput p) {C : ℝ} {T : ℕ → ℝ}
    (hC : 1 ≤ C) (hT : 0 < T 2) (H : Annulus.Defects.Conclusion D C T) :
    δ D.h D.g ≤ ENNReal.ofReal (constant C (T 2)) * D.d.η := by
  have hl := H.low
  rw [ENNReal.ofReal_mul (zero_le_one.trans hC),ENNReal.ofReal_toReal D.d.finite.ne] at hl
  unfold Annulus.Defects.total Annulus.cartesianNorm at hl
  have hp : sup D.h ≤ ENNReal.ofReal C * D.d.η :=
    le_self_add.trans (le_self_add.trans (le_self_add.trans hl))
  have ha : sup D.g ≤ ENNReal.ofReal C * D.d.η :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans hl))
  have hu : unweightedNorm ⊤ 2 (defect D.g) ≤ ENNReal.ofReal C * D.d.η :=
    le_self_add.trans (le_add_self.trans (le_self_add.trans hl))
  have hm : Inversion.Metric D.h := ⟨H.smooth.1,(Cap.physical D).positive⟩
  have h₀ := inverse_zero hm H.elliptic.1
  have h₁ := inverse_one hm H.elliptic.1
  have h₂ := physical_three D H
  have h₃ := auxiliary_three H.smooth.2.2.1 (fun _ hx => (H.outer _ hx).1)
  refine le_trans ?_ (collect hC hT D.d.η)
  exact add_le_add (add_le_add (h₀.trans (mul_le_mul_right (mul_le_mul_right hp _) _))
    (h₁.trans (mul_le_mul_right (mul_le_mul_right h₂ _) _)))
    (add_le_add ((n₀_le D.g).trans (mul_le_mul_right ha _))
      ((n₁_le H.smooth.2.2.1).trans (mul_le_mul_right (h₃.trans (mul_le_mul_right hu _)) _)))

/-- The witness ε* is η₁. Neither the phase nor the frequency
cutoff enters the definition of the two metric sizes. -/
theorem normalized (p : Parameters S) :
    0 < p.η₁ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ D : CutoffInput p,
      δ D.h D.g ≤ ENNReal.ofReal C * D.d.η := by
  obtain ⟨C,T,hC,hT,h⟩ := Annulus.normalized_data p
  exact ⟨p.eta_range.1,constant C (T 2),constant_one hC (hT 2 le_rfl),
    fun D => normalized_bound D hC (hT 2 le_rfl) (h D)⟩

end Curvature.Initial.PhysicalTransfer
