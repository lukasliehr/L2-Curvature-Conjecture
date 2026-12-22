import Curvature.Optical.Bootstrap.GraphPair.Potentials

/-!
# Scalar potentials from the first massive block

Proposition `st:fd113-1:graph-pair`. Work at the original graph
threshold. All five bounds, the strong derivative at both caps and
the two weak equations use the same pair of real paths.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁)
open Massive.Graph (Models)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)
open Planar.Bands (extend extend_mem)

variable {C : Cutoff} {p : Profiles} {K₀ h η s L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

local notation "X₂" => L2Class 2 W₁
local notation "V" => Hs 1 2 W₁

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open Massive.Slice (half)
open Massive.Graph (Uniform)
open Sharp (slab)

structure Solution (B : ℝ) (W : Time s → Hs.realSpace 1 2 X)
    (D : Time s → L2Class 2 X) (w₀ : Hs.realSpace (1/2) 2 X)
    (E : Time s → Hs.realSpace (1/2) 2 X) (w d e : PlaneEvent → X) : Prop where
  continuous : Continuous W
  error : Continuous E
  cap : Hs.realPhysical half.1.le w₀ =
    Hs.realPhysical zero_le_one (W ⟨0,left_mem_Icc.mpr A.duration.le⟩)
  strong : ∀ t : Time s, HasDerivWithinAt
    (extend fun a => Hs.realPhysical zero_le_one (W a)) (D t) (Icc 0 s) t
  equation : ∀ t : Time s, ⇑(D t + Hs.realPhysical half.1.le (E t)) =ᵐ[volume]
    fun x => scalarDatum A (t,x)
  value : BulkVersion (fun a => Hs.realPhysical zero_le_one (W a)) w
  rate : BulkVersion D d
  correction : BulkVersion (fun a => Hs.realPhysical half.1.le (E a)) e
  weak : Potential.Data s w d e (scalarDatum A)
  bound : five W D w₀ E ≤ ENNReal.ofReal (B * η)

theorem solution (hL : 1 ≤ L) :
    ∃ w d e, Solution A (max 1 (totalCost K₀ L)) (primitive A M) (derivative A M)
      (atHalf A M ⟨0,left_mem_Icc.mpr A.duration.le⟩) (remainder A M) w d e := by
  have hw := primitive_continuous A M
  have he := remainder_continuous A M hL
  have hf : AEStronglyMeasurable (scalarDatum A) (slab s) := by
    rw [Sharp.slab_closed]
    exact (scalarDatum_smooth A).continuousOn.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  obtain ⟨w,d,e,h₁,h₂,h₃,h₄⟩ := borel_equation A.duration
    ((Hs.realPhysical zero_le_one).continuous.comp hw) (derivative_continuous A M hL)
    ((Hs.realPhysical half.1.le).continuous.comp he) (primitive_deriv A M hL) hf (scalar_eq A M)
  exact ⟨w,d,e,hw,he,primitive_eq A M _,primitive_deriv A M hL,scalar_eq A M,h₁,h₂,h₃,h₄,
    (five_bound A M hL _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_right _ _) A.positive.le))⟩

def OnFaces (C : Cutoff) (K₀ c B : ℝ) : Prop :=
  ∀ {p : Profiles} {h η s : ℝ} (A : SmallFace C p K₀ h η s), h + η ≤ c →
    ∃ W D w₀ E w d e, Solution A B W D w₀ E w d e

theorem onFaces {c : ℝ} (hL : 1 ≤ L) (H : Uniform (massiveCost K₀) c L block₁) :
    OnFaces C K₀ c (max 1 (totalCost K₀ L)) := by
  intro p h η s A hs
  obtain ⟨w,d,e,hw⟩ := solution A (models A H hs) hL
  exact ⟨_,_,_,_,w,d,e,hw⟩

theorem graph_pair (C : Cutoff) (hk : 1 ≤ K₀) :
    ∃ c L B : ℝ, 0 < c ∧ c ≤ threshold K₀ ∧ 1 ≤ L ∧ 1 ≤ B ∧
      Uniform (massiveCost K₀) c L block₁ ∧ OnFaces C K₀ c B := by
  obtain ⟨c,L,hc,hle,hL,H,_⟩ := Massive.Graph.common C
    (one_le_two.trans (constants hk).2.2.2.2)
  exact ⟨c,L,_,hc,hle,hL,le_max_left _ _,H,onFaces hL H⟩

end Curvature.Optical.Bootstrap.GraphPair
