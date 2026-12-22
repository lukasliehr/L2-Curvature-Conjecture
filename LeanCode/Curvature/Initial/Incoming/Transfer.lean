import Curvature.Initial.Incoming.Covariant
import Curvature.Initial.Incoming.Trace

/-!
# Transfer of the incoming first-order estimate

Use the graph labels on the closed slab. Interpolation gives the
fourth bulk power directly from the second and sixth powers.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Incoming
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength)
open SpatialBounds (vLength DqLength DvLength D2aLength thetaSize v)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open FirstOrder (stripVolume supLeaf tensorCost)
open FirstOrder.Tensor (TField Slot Smooth entry derivSize)
open Parabolic.Graph (labels labels_mem labels_right)

theorem bulk_eq {b : ℝ} {g : Field} {f dt : Label → ℝ} {F : Label → ℝ} {G : Ambient → ℝ}
    (h : GraphMeasures.Data b g f dt) (he : ∀ w ∈ box b, G (Φ f w) = F w)
    (p : ℝ≥0∞) : bulk b g f p F = eLpNorm G p (stripVolume b g f) := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := dV g) h.closed_region.measurableSet] with x hx
  rw [Function.comp_apply,← he _ (labels_mem hx),labels_right hx]

theorem leaf_eq {b : ℝ} {g : Field} {f : Label → ℝ} {F : Label → ℝ} {G : Ambient → ℝ}
    (he : ∀ w ∈ box b, G (Φ f w) = F w)
    (p : ℝ≥0∞) : leafSup b g f p F = supLeaf b g f G p := by
  refine iSup_congr fun s => iSup_congr fun hs => ?_
  rw [show (fun y => F (s,y)) = fun y => G (Φ f (s,y)) from
    funext fun _ => (he _ ⟨hs,trivial⟩).symm]
  rfl

structure Control {ι : Type} (b : ℝ) (g : Field) (f : Label → ℝ)
    (F : Label → ℝ) (T : ι → Label → ℝ) (A : ℝ≥0∞) : Prop where
  M₂ : leafSup b g f 2 F ≤ A
  M₄ : leafSup b g f 4 F ≤ A
  two : bulk b g f 2 F ≤ A
  four : bulk b g f 4 F ≤ A
  six : bulk b g f 6 F ≤ A
  joint : leafSup b g f 4 F + bulk b g f 6 F ≤ A
  half : ∀ s ∈ times b, ∀ i, size (1/2) (fun y => (T i (s,y) : ℂ)) ≤ A

theorem Control.mono {ι : Type} {b : ℝ} {g : Field} {f F : Label → ℝ}
    {T : ι → Label → ℝ} {A B : ℝ≥0∞} (h : Control b g f F T A) (he : A ≤ B) :
    Control b g f F T B :=
  ⟨h.M₂.trans he,h.M₄.trans he,h.two.trans he,h.four.trans he,h.six.trans he,
    h.joint.trans he,fun s hs i => (h.half s hs i).trans he⟩

theorem split {x y z : ℝ≥0∞} (h : x+y ≤ z) : x ≤ z ∧ y ≤ z :=
  ⟨le_self_add.trans h,le_add_self.trans h⟩

variable {C ε b : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : NormalizedPrefix C ε g₀ k₀ Q u b)

local notation "g" => (rotate Q g₀)
local notation "f" => u.solution.f
include H

theorem transfer {r s : ℕ} (T : TField 1 r s) (hT : Smooth b f T)
    {F G : Label → ℝ} {U : Slot 1 r s → Label → ℝ}
    (he : ∀ w ∈ box b, FirstOrder.Tensor.size g T (Φ f w) = F w)
    (hd : ∀ w ∈ box b, derivSize b g f T (Φ f w) = G w)
    (hu : ∀ i, ∀ w ∈ box b, entry T i (Φ f w) = U i w)
    (hz : ∀ i y, entry T i (Φ f (-2,y)) = 0)
    (hg : bulk b g f 2 G < ⊤) :
    Control b g f F U (ENNReal.ofReal (tensorCost 1 r s C) * bulk b g f 2 G) := by
  have hh := FirstOrder.first_order H.measures H.compact H.prepared.constant
    H.prepared.positive_size.le H.prepared.unit_size H.derivative_bound T hT
  rw [bulk_eq H.measures hd] at hg ⊢
  obtain ⟨z,hz',ht⟩ := hh.vanishing hz hg
  have hs := (split ht).1
  have hb := (split (split ht).2).1
  have hp := (split hs).2
  have h₄ := (split (split hs).1).2
  have h₂ := (split (split (split hs).1).1).2
  have h₆ := (split (split (split (split hs).1).1).1).2
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [leaf_eq he]; exact h₂
  · rw [leaf_eq he]; exact h₄
  · rw [bulk_eq H.measures he]; exact hb
  · rw [bulk_eq H.measures he]
    have hc := (FirstOrder.Tensor.components H.measures T hT.regular).length
    exact FirstOrder.four_of_two_six
      (hc.aestronglyMeasurable H.measures.closed_region.measurableSet) hb h₆
  · rw [bulk_eq H.measures he]; exact h₆
  · rw [leaf_eq he,bulk_eq H.measures he,add_comm]
    exact (add_le_add (le_add_self.trans le_self_add) le_rfl).trans (split hs).1
  intro t htime i
  rw [show (fun y => (U i (t,y) : ℂ)) = fun y => (entry T i (Φ f (t,y)) : ℂ) from
    funext fun y => congrArg Complex.ofReal (hu i _ ⟨htime,trivial⟩).symm]
  exact (half_trace hz' i t htime).trans hp

end Curvature.Initial.Incoming
