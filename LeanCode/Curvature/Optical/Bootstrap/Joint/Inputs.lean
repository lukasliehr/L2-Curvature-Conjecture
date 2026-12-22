import Curvature.Optical.Bootstrap.Joint.Substitution
import Curvature.Optical.Bootstrap.Torsion
import Curvature.Optical.Bootstrap.Shear

/-!
# Real fields for the coupled estimate

For `st:fd112-2:mass`, both operators have the same domain and
estimates before and after the choice of a particular datum. Enlarge
the bounds while retaining all primitive and bulk representatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff slab time Q primitive)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy M)
open Resolvent (Slab mixed gradient)
open Sobolev (Gradient L2Class)
open Planar.Euclidean (Output)
open Planar.Bands (realFourier)
open Integrated (term)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {V W E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open Resolvent (Decomposes pairEnergy pair_comparison energyCost)

variable {Cₛ R K L : ℝ} {w e : PlaneEvent → X}

theorem promote {r : ℕ} {F : PlaneEvent → ListSpace r} {b : PlaneEvent → V}
    {P G : PlaneEvent → Grad r} {d : Slab s (Grad r)}
    {T : Slab s V →L[ℝ] Slab s (Grad r)}
    (H : Resolvent.Result A F b K P G d T) (hk : K ≤ L) :
    Resolvent.Result A F b L P G d T :=
  ⟨H.primitive,H.error,H.weak,H.mem,H.last,H.equation,H.operator.mono hk,
    H.estimate.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hk A.positive.le))⟩

def inputCost (K₀ R Cₛ : ℝ) :=
  max (max (Shear.cost K₀ R) (Torsion.cost K₀ R Cₛ)) (energyCost K₀ * Cₛ)

theorem inputCost_one (K₀ R Cₛ : ℝ) : 1 ≤ inputCost K₀ R Cₛ :=
  le_max_of_le_left (le_max_of_le_left (Shear.cost_one _ _))

theorem inputs (hr : Decomposes A Resolvent.first R) (hs : Decomposes A Resolvent.second R)
    (hc : 0 < Cₛ) (hw : Hodge.WeakTime s w (GraphPair.scalarDatum A - e))
    (hb : pairEnergy A w + mixed C s e ≤ ENNReal.ofReal (Cₛ*η)) :
    Nonempty (Inputs A (inputCost K₀ R Cₛ)) := by
  obtain ⟨P,G,d,T,hT⟩ := Shear.result A hs
  obtain ⟨P',G',d',T',hT'⟩ := Torsion.torsion A hr hc hw hb
  refine ⟨⟨inputCost_one _ _ _,P,G,d,T,promote A hT (le_max_of_le_left (le_max_left _ _)),
    P',G',d',T',promote A hT' (le_max_of_le_left (le_max_right _ _)),w,e,hw,?_⟩⟩
  have hn := Resolvent.energyCost_one K₀
  have he := add_le_add (pair_comparison A w).1 (show mixed C s e ≤
    ENNReal.ofReal (energyCost K₀) * mixed C s e from
    le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hn))
  rw [← mul_add] at he
  refine (he.trans (mul_le_mul_right hb _)).trans ?_
  rw [← ENNReal.ofReal_mul (zero_le_one.trans hn),← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) A.positive.le)

end Curvature.Optical.Bootstrap.Joint
