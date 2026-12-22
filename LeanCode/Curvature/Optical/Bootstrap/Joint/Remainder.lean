import Curvature.Optical.Bootstrap.Joint.Cap.Transfer
import Curvature.Optical.Bootstrap.Resolvent.Result
import Curvature.Optical.Bootstrap.Scalar

/-!
# Final gradient remainder and ray estimate

Step 4 of `st:fd112-2:mass`. Once the input to the linear map has
finite mixed norm, add its actual bulk representative to the fixed
error. Use that same sum in the weak time equation, the ray estimate
and the real heat norm with the derivative index first.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff slab Q)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy)
open Resolvent (Slab mixed mixed_add mixed_toLp gradientEnergy gradientWords energyCost)
open Massive (heatCost)
open Massive.EnergyProduct (restrict)
open Sobolev (Gradient)
open Heat (Profiles)
open Scalar (add_bound)

variable {C : Cutoff} {p : Profiles} {K₀ h η s K B L : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : PlaneEvent → ListSpace r} {b : PlaneEvent → V}
    {P G : PlaneEvent → Gradient 2 (ListSpace r)} {d : Slab s (Gradient 2 (ListSpace r))}
    {T : Slab s V →L[ℝ] Slab s (Gradient 2 (ListSpace r))}
    (H : Resolvent.Result A F b K P G d T)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

def remainderCost (K₀ : ℝ) (p : Profiles) (r : ℕ) (K B L : ℝ) :=
  let m := |K| + |K| * |L|
  max 1 (WeakRay.cost K₀ r * (|B| + |K| + m) + energyCost K₀ * |K| +
    heatCost (massiveCost K₀) (r+1) p * m)

theorem remainderCost_one (K₀ : ℝ) (p : Profiles) (r : ℕ) (K B L : ℝ) :
    1 ≤ remainderCost K₀ p r K B L := le_max_left _ _

theorem remainderCost_nonneg (K₀ : ℝ) (p : Profiles) (r : ℕ) (K B L : ℝ) :
    0 ≤ remainderCost K₀ p r K B L := zero_le_one.trans (remainderCost_one _ _ _ _ _ _)

include A in
private theorem promote_size {x : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal (K*η)) :
    x ≤ ENNReal.ofReal (|K| * η) :=
  hx.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self K) A.positive.le))

theorem remainder_mixed (hm : mixed C s b ≤ ENNReal.ofReal (L*η)) :
    mixed C s (G + ⇑(T (H.last.toLp b))) ≤ ENNReal.ofReal ((|K| + |K| * |L|)*η) := by
  have ht := H.operator.fourier (H.last.toLp b)
  rw [mixed_toLp C H.last] at ht
  have hT := ht.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self K))
    (promote_size A hm))
  rw [← ENNReal.ofReal_mul (abs_nonneg _),← mul_assoc] at hT
  exact (mixed_add _ _ _ _).trans (add_bound (abs_nonneg _) (by positivity) A.positive.le
    (promote_size A (le_add_self.trans H.estimate)) hT)

theorem remainder_weak :
    Hodge.WeakTime s P (Resolvent.gradient A F - (G + ⇑(T (H.last.toLp b)))) := by
  refine Sobolev.HasWeakDeriv.congr H.weak EventuallyEq.rfl ?_
  rw [← Sharp.slab_open]
  filter_upwards [H.equation] with z hz
  rw [Pi.sub_apply,Pi.add_apply,hz,add_assoc,add_sub_cancel_right]

include H in
theorem remainder (hr : r = 1 ∨ r = 2) (hF : ContDiffOn ℝ ∞ F (Planar.strip s))
    (hB : energy s F ≤ ENNReal.ofReal (B*η)) (hm : mixed C s b ≤ ENNReal.ofReal (L*η)) :
    ∃ G' : PlaneEvent → Gradient 2 (ListSpace r), StronglyMeasurable G' ∧
      MemLp G' 2 (slab s) ∧ Hodge.WeakTime s P (Resolvent.gradient A F - G') ∧
      Q s F + gradientEnergy A P + A.comparison.P0 p (restrict s (gradientWords r ∘ G')) ≤
        ENNReal.ofReal (remainderCost K₀ p r K B L * η) := by
  let G' := G + ⇑(T (H.last.toLp b))
  have hg : StronglyMeasurable G' := H.error.add (Lp.stronglyMeasurable _)
  have hw := remainder_weak A H
  refine ⟨G',hg,H.mem.add (Lp.memLp _),hw,?_⟩
  have hη := A.positive.le
  have hd := remainder_mixed A H hm
  have hq := WeakRay.apply_bound A hF hw
    (add_bound (by positivity) (by positivity) hη
      (add_bound (abs_nonneg _) (abs_nonneg _) hη (promote_size A hB)
        (promote_size A (le_self_add.trans H.estimate))) hd)
  have hi := le_self_add.trans (H.intrinsic hr)
  have he := zero_le_one.trans (Resolvent.energyCost_one K₀)
  have hi' := hi.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self K) he) hη))
  have hp := (gradient_heat A hg (hd.trans_lt ENNReal.ofReal_lt_top)).trans
    (mul_le_mul_right hd _)
  have hk := zero_le_one.trans (Massive.heatCost_one (massiveCost K₀) (r+1) p)
  rw [← ENNReal.ofReal_mul hk,← mul_assoc] at hp
  have hc := WeakRay.cost_one K₀ r
  exact (add_bound (by positivity) (by positivity) hη
    (add_bound (by positivity) (by positivity) hη hq hi') hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hη))

end Curvature.Optical.Bootstrap.Joint
