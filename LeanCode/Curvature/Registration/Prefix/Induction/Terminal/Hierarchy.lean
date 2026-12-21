import Curvature.Registration.Prefix.Induction.Terminal.Measure
import Curvature.Registration.Prefix.JetEnergy.Slices

/-!
# Summing all orders on the terminal leaf

For st:fd195-2:induction, Step 3, the order-zero term is the
undifferentiated array at order one. Every positive order uses
the derivative bound at its own order. A common factor may be
chosen before the member and after fixing j.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Extension.Classical (Choices Setup)
open Harmonic (X)
open Sequence (ellTwo)
attribute [local instance] Temporal.Space.leaf_countable

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀}

namespace Prefix.Jets
namespace Setting

variable {A : NormalizedInput s cStar Cext M η} {ι : Type*}
    {P : Family.Registered W F A.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Setting A P j ηE ME)

include h

theorem terminal_hierarchy {B : ℝ≥0∞}
    (hs : ∀ i, ∀ q : ℕ, q+1 ≤ j →
      eLpNorm (fun x => (P.I i).jetArray (q+1) (0,x)) 2
        (((P.I i).coord.μ 0).restrict ((P.comparison i).setting.region.cut 0)) ≤
          B * (P.I i).Y (q+1))
    (q : ℕ) (hq : q ≤ j) :
    eLpNorm ((W.scaledLeaf W.b W.scale).WLength q) 2 (W.leafVolume W.b) ≤
      (sliceFactor F ME + B) * ellTwo (fun i => (P.I i).totalY j) := by
  apply P.terminal_order q
  intro i
  cases q with
  | zero =>
    have ht : (0 : ℝ) ∈ (P.I i).cut.J :=
      right_mem_Icc.mpr (neg_nonpos.mpr (P.I i).G.length.1.le)
    exact (h.array_bound i 0 0 ht).two.trans
      (mul_le_mul' le_self_add ((P.I i).Y_le_total le_rfl h.positive))
  | succ q =>
    exact (hs i q hq).trans (mul_le_mul' le_add_self
      ((P.I i).Y_le_total (Nat.succ_pos _) hq))

theorem terminal_sum {B : ℝ≥0∞}
    (hs : ∀ i, ∀ q : ℕ, q+1 ≤ j →
      eLpNorm (fun x => (P.I i).jetArray (q+1) (0,x)) 2
        (((P.I i).coord.μ 0).restrict ((P.comparison i).setting.region.cut 0)) ≤
          B * (P.I i).Y (q+1)) :
    W.jetSize j W.b ≤ (j+1 : ℝ≥0∞) * (sliceFactor F ME + B) *
      ellTwo (fun i => (P.I i).totalY j) := by
  have H := Finset.sum_le_sum (s := Finset.range (j+1))
    (fun q hq => h.terminal_hierarchy hs q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_assoc] at H
  exact H

end Setting
end Prefix.Jets
end Curvature.Registration
