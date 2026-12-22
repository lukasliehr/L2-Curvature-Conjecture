import Curvature.Optical.Bootstrap.Joint.Known.Basic
import Curvature.Optical.Bootstrap.Joint.Path

/-!
# Combining known forcing terms in the two rows

For `st:fd112-2:mass`, retain the common factor η and add
the costs of a weak derivative and the known part of its error.
Only the error requires a bulk Fourier sum.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Known

open Sharp (Cutoff)
open Sharp.Euclidean (energy M)
open Integrated (term)
open Resolvent (mixed)
open Heat (Profiles)

variable {C : Cutoff} {p : Profiles} {K₀ h η s a b c : ℝ} (A : SmallFace C p K₀ h η s)
    {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : V →L[ℝ] W →L[ℝ] E) {v : PlaneEvent → V} {P d g : PlaneEvent → W}

namespace Bound

variable {x y : PlaneEvent → E}

theorem add (hx : Bound C s η x a) (hy : Bound C s η y b) :
    Bound C s η (x+y) (a+b) := by
  refine ⟨by rw [add_mul]; exact add_nonneg hx.nonneg hy.nonneg,
    hx.measurable.add hy.measurable,?_⟩
  rw [add_mul,ENNReal.ofReal_add hx.nonneg hy.nonneg]
  exact hx.estimate.add hy.estimate

theorem sub (hx : Bound C s η x a) (hy : Bound C s η y b) :
    Bound C s η (x-y) (a+b) := by
  refine ⟨by rw [add_mul]; exact add_nonneg hx.nonneg hy.nonneg,
    hx.measurable.sub hy.measurable,?_⟩
  rw [add_mul,ENNReal.ofReal_add hx.nonneg hy.nonneg]
  exact hx.estimate.sub hy.estimate

theorem smul (hx : Bound C s η x a) (r : ℝ) : Bound C s η (r • x) (|r| * a) := by
  refine ⟨by rw [mul_assoc]; exact mul_nonneg (abs_nonneg _) hx.nonneg,
    hx.measurable.const_smul r,?_⟩
  rw [mul_assoc,ENNReal.ofReal_mul (abs_nonneg _)]
  exact hx.estimate.smul r

end Bound

def pairCost (a b c : ℝ) := dCost B a b + cCost B a c

include A in
theorem pair (hc : ContDiffOn ℝ ∞ v (Planar.strip s))
    (hv : energy s v ≤ ENNReal.ofReal (a*η)) (hm : M s v ≤ ENNReal.ofReal (a*(h+η)))
    (hp : energy s P ≤ ENNReal.ofReal (b*η)) (hd : Hodge.WeakTime s P d)
    (hg : mixed C s g ≤ ENNReal.ofReal (c*η)) :
    Bound C s η (term B v (d+g)) (pairCost B a b c) := by
  have he : term B v (d+g) = term B v d + term B v g :=
    funext fun z => map_add (B (v z)) (d z) (g z)
  rw [he]
  exact (derivative A B hv hp hd).add (coefficient A B hc hm hg)

end Curvature.Optical.Bootstrap.Joint.Known
