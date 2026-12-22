import Curvature.Optical.Bootstrap.GraphPair.Real.Projection
import Curvature.Optical.Bootstrap.GraphPair.Velocity

/-!
# The scalar curvature datum in the real lists

For step 4 of `st:fd113-1:graph-pair`, the cap and the order-one
path project to the same physical representative. The error in the
real equation is the negative of the correction added to the velocity.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁)
open Massive.Graph (Models)
open Massive.Slice (half)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 400000

theorem realHs_lower_physical {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : Hs b 2 W₁) :
    Hs.realPhysical ha (realHs a (Hs.lower hab u)) =
      Hs.realPhysical (ha.trans hab) (realHs b u) := by
  rw [realHs_physical,realHs_physical]
  unfold Hs.physical
  simp only [ContinuousLinearMap.comp_apply,Hs.lower_trans]

def scalarDatum (z : PlaneEvent) : X :=
  WithLp.toLp 2 ![A.setting.n z * A.setting.ρ z,A.setting.n z * CutTrace.sigma A.setting z]

theorem realPair_datum (z : PlaneEvent) :
    realPair (GraphSource.datum A z) = scalarDatum A z := by
  apply PiLp.ext
  intro i
  rw [realPair_apply]
  fin_cases i <;> rfl

theorem scalarDatum_smooth : ContDiffOn ℝ ∞ (scalarDatum A) (Planar.strip s) :=
  (realPair.contDiff.comp_contDiffOn (GraphSource.datum_smooth A)).congr
    fun z _ => (realPair_datum A z).symm

theorem realL2_datum (t : Time s) :
    ⇑(realL2 (datumL2 A t)) =ᵐ[volume] fun x => scalarDatum A (t,x) := by
  filter_upwards [realL2_ae (datumL2 A t),datumL2_ae A t] with x hx he
  rw [hx,he,realPair_datum]

theorem real_velocity (t : Time s) (g : Lp W₁ (4/3) (volume : Measure X)) :
    realL2 (datumL2 A t) = realL2 (velocity A M t g) +
      Hs.realPhysical half.1.le (-realHs (1/2) (velocityCorrection A M t g)) := by
  rw [velocity,map_add,map_neg,realHs_physical,add_neg_cancel_right]

end Curvature.Optical.Bootstrap.GraphPair
