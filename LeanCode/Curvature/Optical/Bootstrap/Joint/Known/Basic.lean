import Curvature.Optical.Bootstrap.Joint.Path.Basic
import Curvature.Optical.Bootstrap.Integrated

/-!
# Estimates for individual known sources

In `st:fd112-2:mass` the integrated derivative estimate must refer
to the specified weak time derivative, independently of the chosen
energy record. The multiplier estimate also applies when the second
factor is only a product-measure representative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Known

open Sharp (X Cutoff slab)
open Sharp.Euclidean (energy energy_finite_iff M)
open Massive.EnergySpace (components_iff)
open Integrated (term)
open Resolvent (mixed mixed_mem)
open Heat (Profiles)

variable {C : Cutoff} {p : Profiles} {K₀ h η s a b : ℝ} (A : SmallFace C p K₀ h η s)
    {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : V →L[ℝ] W →L[ℝ] E) {v : PlaneEvent → V} {P d g : PlaneEvent → W}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

structure Bound (C : Cutoff) (s η : ℝ) (u : PlaneEvent → E) (D : ℝ) : Prop where
  nonneg : 0 ≤ D*η
  measurable : AEStronglyMeasurable u (slab s)
  estimate : Estimate C s u (ENNReal.ofReal (D*η))

def dCost (a b : ℝ) := |Integrated.derivativeCost B| * |a| * |b|
def cCost (a b : ℝ) := |Integrated.coeffCost B| * (2 * |a|) * |b|

private theorem product_le {x y : ℝ≥0∞} {m r : ℝ} (hη : 0 ≤ η) (hm : 0 ≤ m)
    (hx : x ≤ ENNReal.ofReal m) (hy : y ≤ ENNReal.ofReal (b*η)) :
    ENNReal.ofReal r * x * y ≤ ENNReal.ofReal (|r| * m * |b| * η) := by
  rw [mul_assoc (|r| * m),ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) hm),
    ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _)) hx)
    (hy.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hη)))

include A

theorem derivative (hv : energy s v ≤ ENNReal.ofReal (a*η))
    (hp : energy s P ≤ ENNReal.ofReal (b*η)) (hd : Hodge.WeakTime s P d) :
    Bound C s η (term B v d) (dCost B a b) := by
  letI := FiniteDimensional.complete ℝ W
  obtain ⟨u⟩ := (components_iff A.duration).mp ((energy_finite_iff _).mp
    (hv.trans_lt ENNReal.ofReal_lt_top))
  obtain ⟨w⟩ := (components_iff A.duration).mp ((energy_finite_iff _).mp
    (hp.trans_lt ENNReal.ofReal_lt_top))
  obtain ⟨hi,ho,hb⟩ := Integrated.derivative C B A.duration u w
  have he : w.derivative =ᵐ[slab s] d := by
    rw [Sharp.slab_open]
    exact Sobolev.HasWeakDeriv.unique w.weak hd
  have he' : term B v w.derivative =ᵐ[slab s] term B v d :=
    he.mono fun z hz => congrArg (B (v z)) hz
  have hη := A.positive
  refine ⟨by unfold dCost; positivity,hi.aestronglyMeasurable.congr he',ho.congr he',?_⟩
  rw [Integrated.fourier_congr C ho he']
  have ha := (mul_le_mul_of_nonneg_right (le_abs_self a) hη.le).trans
    (mul_le_of_le_one_right (abs_nonneg _) A.input.size.2)
  exact hb.trans (product_le hη.le (abs_nonneg a) (hv.trans (ENNReal.ofReal_le_ofReal ha)) hp)

theorem coefficient (hc : ContDiffOn ℝ ∞ v (Planar.strip s))
    (hv : M s v ≤ ENNReal.ofReal (a*(h+η))) (hg : mixed C s g ≤ ENNReal.ofReal (b*η)) :
    Bound C s η (term B v g) (cCost B a b) := by
  have hm : AEStronglyMeasurable v (slab s) := by
    rw [Sharp.slab_closed]
    exact hc.continuousOn.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hi := hg.trans_lt ENNReal.ofReal_lt_top
  have hw := mixed_mem hi
  obtain ⟨_,ho,_,hb⟩ := Integrated.coefficient C B A.duration hm
    (hv.trans_lt ENNReal.ofReal_lt_top) hw
  have hη := A.positive
  refine ⟨by unfold cCost; positivity,Integrated.measurable B hm hw.1,ho,(hb hi).trans ?_⟩
  have ha : a*(h+η) ≤ 2*|a| := by
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul (le_abs_self a) (by linarith only [A.input.ray.2,A.input.size.2])
      (add_nonneg A.input.ray.1 hη.le) (abs_nonneg _)
  exact product_le hη.le (by positivity : 0 ≤ 2*|a|) (hv.trans (ENNReal.ofReal_le_ofReal ha)) hg

theorem cubic (hc : ContDiffOn ℝ ∞ v (Planar.strip s))
    (hv : M s v ≤ ENNReal.ofReal (a*(h+η))) (hg : mixed C s g ≤ ENNReal.ofReal (b*η^2)) :
    Bound C s η (term B v g) (cCost B a b) := by
  have hh : η^2 ≤ η := by nlinarith only [A.positive,A.input.size.2]
  have he := hg.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul (le_abs_self b) hh (sq_nonneg _) (abs_nonneg _)))
  simpa only [cCost,abs_abs] using coefficient A B hc hv he

end Curvature.Optical.Bootstrap.Joint.Known
