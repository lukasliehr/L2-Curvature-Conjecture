import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Angular

/-!
# Second angular mean curvature on each leaf

Lemma 49.25 (`st:initial-angular:second-A`), part 1. Pair the second
fundamental form k with W twice, or with N and Z. The corresponding
costs are quadratic in the first estimate constant and linear in M.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse.Factors
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form)
open Norms (timeSup leafH mixedH leafLp mixedLp stripSup stripLp magnitude)
open Low (vectorSize kArray)
open VectorTrace.Elliptic (covTwo_le normal_length)
open VectorTrace.Bulk (pull_measurable)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε C₁ M : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {d : Direction w} {s : ℝ} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (hfirst : First.Output F g w d ε C₁) (hM : Size F g w d M)

local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "N" => F.N g w
local notation "b" => F.secondLapse w g d
local notation "L" => ENNReal.ofReal CL
local notation "m" => ENNReal.ofReal M
local notation "C" => ENNReal.ofReal C₁
local notation "E" => ENNReal.ofReal (CL * ε)

include H

theorem H₂_regular (d : Direction w) : Regular (F.S w) (F.H₂ w g d) :=
  (H.inverse.joint_H H.ambient).variation H.inverse d 2

theorem k_pair {V Y : Ambient → Ambient} (hV : Regular (F.S w) V)
    (hY : Regular (F.S w) Y) :
    Regular (F.S w) (fun x => form (k x) (V x) (Y x)) :=
  ((((FirstNormal.Bulk.regular_k H w).post VectorTrace.covTwoL.contDiff).apply hV).apply hY)

theorem H₂_eq (d : Direction w) {x : Ambient} (hx : x ∈ F.S w) :
    F.H₂ w g d x = -F.secondLapse w g d x +
      2 * form (k x) (F.W w g d x) (F.W w g d x) +
      2 * form (k x) (F.N g w x) (F.Z w g d x) := by
  have hw := H.inverse.regular_W H.ambient d
  have hz := H.inverse.regular_Z H.ambient d
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hb := H.inverse.regular_secondLapse H.ambient d
  refine FirstNormal.closed_eq (H₂_regular H d).smooth.continuousOn
    ((hb.smooth.continuousOn.neg.add (continuousOn_const.mul
      (k_pair H hw hw).smooth.continuousOn)).add
        (continuousOn_const.mul (k_pair H hn hz).smooth.continuousOn))
    (fun _ hy => (H.normalize_mean d hy).2) hx

theorem k_pair_four {V Y : Ambient → Ambient} {A B : ℝ≥0∞}
    (hV : stripSup F w (vectorSize g V) ≤ A)
    (hY : stripSup F w (vectorSize g Y) ≤ B) (hs : s ∈ Continuity.times 2) :
    leafLp F g w s 4 (fun x => form (k x) (V x) (Y x)) ≤ A * B * E := by
  have hk := VectorTrace.magnitude_continuous H (FirstNormal.Bulk.regular_k H w)
  have he : leafLp F g w s 4 (magnitude g (kArray k)) ≤ E :=
    (le_iSup₂_of_le s hs le_rfl).trans (k_four H w)
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 4
    (pull_measurable (g := g) hk hs) ?_) (mul_le_mul_right he _)
  refine .of_forall fun y => ?_
  let x := F.X w (s,y)
  have hx : x ∈ F.S w := F.mem w ⟨hs,trivial⟩
  have hv : ‖vectorSize g V x‖ₑ ≤ A := (le_iSup₂_of_le x hx le_rfl).trans hV
  have hy : ‖vectorSize g Y x‖ₑ ≤ B := (le_iSup₂_of_le x hx le_rfl).trans hY
  have hh := covTwo_le (H.ambient.data.positive x) (kArray k x) (V x) (Y x)
  rw [FirstNormal.covTwo_k] at hh
  have hb : ‖form (k x) (V x) (Y x)‖ₑ ≤
      ‖magnitude g (kArray k) x‖ₑ * ‖vectorSize g V x‖ₑ * ‖vectorSize g Y x‖ₑ := by
    rw [← ofReal_norm,Real.norm_eq_abs,Real.enorm_of_nonneg (show 0 ≤ magnitude g (kArray k) x from Norms.length_nonneg _ _),
      Real.enorm_of_nonneg (show 0 ≤ vectorSize g V x from Real.sqrt_nonneg _),
      Real.enorm_of_nonneg (show 0 ≤ vectorSize g Y x from Real.sqrt_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (Norms.length_nonneg _ _)
      (show 0 ≤ Continuity.length (g x) (V x) from Real.sqrt_nonneg _)),
      ENNReal.ofReal_mul (Norms.length_nonneg _ _)]
    rfl
  rw [mul_assoc] at hb
  exact hb.trans ((mul_le_mul_right (mul_le_mul' hv hy) _).trans_eq (mul_comm ..))

include hsmall hfirst hM

theorem mean_second_four :
    timeSup (fun s => leafLp F g w s 4 (F.H₂ w g d)) ≤ (L + 2*C^2 + 2)*m := by
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hw := H.inverse.regular_W H.ambient d
  have hz := H.inverse.regular_Z H.ambient d
  have hb := H.inverse.regular_secondLapse H.ambient d
  have hN : stripSup F w (vectorSize g N) ≤ 1 := by
    refine iSup₂_le fun y hy => ?_
    rw [vectorSize,normal_length H hy]
    simp
  have hk : E ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  refine iSup₂_le fun s hs => ?_
  let μ := F.chartArea g w s
  let f := F.pullScalar w b s
  let u := F.pullScalar w (fun x => form (k x) (W x) (W x)) s
  let z := F.pullScalar w (fun x => form (k x) (N x) (Z x)) s
  have hf : AEStronglyMeasurable f μ := pull_measurable hb.smooth.continuousOn hs
  have hu : AEStronglyMeasurable u μ := pull_measurable (k_pair H hw hw).smooth.continuousOn hs
  have hZ : AEStronglyMeasurable z μ := pull_measurable (k_pair H hn hz).smooth.continuousOn hs
  have h₁ : eLpNorm f 4 μ ≤ L*m := (le_iSup₂_of_le s hs le_rfl).trans (second_four H hM)
  have h₂ : eLpNorm u 4 μ ≤ C^2*m :=
    (k_pair_four H hfirst.normal hfirst.normal hs).trans
      (by rw [sq]; exact mul_le_mul_right (hk.trans hM.one) _)
  have h₃ : eLpNorm z 4 μ ≤ m := (k_pair_four H hN hM.normal hs).trans
    (by rw [one_mul]; exact mul_le_of_le_one_right zero_le hk)
  have he : F.pullScalar w (F.H₂ w g d) s = -f + (2:ℝ) • u + (2:ℝ) • z := by
    funext y
    exact H₂_eq H d (F.mem w (z := (s,y)) ⟨hs,trivial⟩)
  have ht : (1:ℝ≥0∞) ≤ 4 := by norm_num
  change leafLp F g w s 4 (F.H₂ w g d) ≤ _
  rw [leafLp,he]
  refine (eLpNorm_add_le (hf.neg.add (hu.const_smul (2:ℝ))) (hZ.const_smul (2:ℝ)) ht).trans ?_
  refine (add_le_add_left (eLpNorm_add_le hf.neg (hu.const_smul (2:ℝ)) ht) _).trans ?_
  simp only [eLpNorm_neg,eLpNorm_const_smul,← ofReal_norm,
    Real.norm_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),ENNReal.ofReal_ofNat]
  exact (add_le_add (add_le_add h₁ (mul_le_mul_right h₂ 2))
    (mul_le_mul_right h₃ 2)).trans_eq (by ring)

end Curvature.Initial.ForcedStrip.SecondLapse.Factors
