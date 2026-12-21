import Curvature.Registration.ReferenceSlab.Basic
import Curvature.Registration.Reversal

/-!
# The two labelled forward developments

Item (1) of `st:fm188-1:signed-reference`. On the terminal slab the
forward development uses the negated clock and the negated second
form. The equivalence of level sets transports the existing leaf
atlases, including the end faces. All labels remain Cartesian.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf)
open Extension.Classical (Choices Setup ReferenceData)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
variable {c : Choices} {s : Setup c} {terminal : Bool}

namespace UnitTime

/-- Conversion from the signed clock to its forward clock. -/
def toForward : (terminal : Bool) → Change (domain terminal) forward.toDomain
  | false =>
    { e := Homeomorph.refl _
      slope := 1
      sign := .inl rfl
      mem := fun _ => Iff.rfl
      smooth := contDiff_id
      derivative := hasDerivAt_id'
      inverse := hasDerivAt_id' }
  | true =>
    { e := Homeomorph.neg ℝ
      slope := -1
      sign := .inr rfl
      mem := by
        intro r
        change r ∈ Icc (-1:ℝ) 0 ↔ -r ∈ Icc 0 1
        rw [mem_Icc,mem_Icc]
        constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
      smooth := contDiff_id.neg
      derivative := fun r => (hasDerivAt_id' r).neg
      inverse := fun r => (hasDerivAt_id' r).neg }

end UnitTime

namespace Sharp

variable (D : ReferenceData s) (terminal : Bool)

def forwardSecond : BilinearField S X := if terminal then -(second D) else second D

/-- The fields required by the actual initial datum of the development.
The metric and second form are fixed before this proof record. -/
structure Valid : Prop where
  riemannian : IsRiemannian S (metric D)
  complete : riemannian.LengthComplete
  regular : Atlas.SmoothEntries Initial.basis (forwardSecond D terminal)
  symmetric : ∀ x u v, forwardSecond D terminal x u v = forwardSecond D terminal x v u
  constraints : Initial.Constraints riemannian (forwardSecond D terminal)

def Valid.datum {D : ReferenceData s} {terminal : Bool} (h : Valid D terminal) : MaximalData where
  M := X
  g := metric D
  metric := h.riemannian
  complete := h.complete
  k := forwardSecond D terminal
  regular := h.regular
  symmetric := h.symmetric
  constraints := h.constraints

end Sharp

namespace UnitSlab

open UnitTime (toForward forward)
variable (R : UnitSlab terminal)

abbrev forwardClock := (toForward terminal).clock R.τ

abbrev forwardProduct := (toForward terminal).labels R.Y

def ForwardRecord (D : ReferenceData s) : Prop :=
  letI := (toForward terminal).charts (t := R.τ)
  letI := (toForward terminal).manifold (t := R.τ)
  ∃ h : Sharp.Valid D terminal,
    Development h.datum A forward R.g R.forwardClock R.cap R.forwardProduct

theorem smooth_forward : SmoothScalar A R.forwardClock :=
  (toForward terminal).smooth_clock R.slab.clock

theorem reversed_clock (R : UnitSlab true) (p : R.M) : R.forwardClock p = -R.τ p := rfl

theorem reversed_product (R : UnitSlab true) (r : ℝ) (x : X) :
    R.Y (r,x) = R.forwardProduct (-r,x) := by
  change R.Y (r,x) = R.Y (- -r,x)
  rw [neg_neg]

theorem reversed_normal (R : UnitSlab true) (p : R.M) :
    normal A R.g R.forwardClock p = -R.T p :=
  ((toForward true).normal_eq R.slab.slab.clock p).trans (neg_one_smul ℝ _)

def P (p : R.M) : X :=
  R.ι.symm ((R.slab.parametrization (UnitTime.zero terminal)).label p)

theorem product_left (r : R.J) (x : X) : R.P (R.Y (r.val,x)) = x := by
  let h := R.slab.parametrization (UnitTime.zero terminal)
  exact (congrArg R.ι.symm (h.label_map r (R.ι x))).trans (R.ι.symm_apply_apply x)

theorem product_right (p : R.M) : R.Y (R.τ p,R.P p) = p := by
  let h := R.slab.parametrization (UnitTime.zero terminal)
  let r : R.J := ⟨R.τ p,R.slab.values p⟩
  rw [Y,P,R.ι.apply_symm_apply]
  exact congrArg Subtype.val (h.map_label r ⟨p,rfl⟩)

theorem inverse_label (r : R.J) (p : R.Slice r) : (R.label r).symm p = R.P p.val := by
  obtain ⟨x,rfl⟩ := (R.label r).surjective p
  change (R.label r).symm (R.label r x) = R.P (R.label r x).val
  rw [Diffeomorph.symm_apply_apply,R.label_val,R.product_left]

theorem forward_left (r : forward) (x : X) : R.P (R.forwardProduct (r.val,x)) = x :=
  R.product_left ((toForward terminal).index.symm r) x

theorem forward_right (p : R.M) : R.forwardProduct (R.forwardClock p,R.P p) = p := by
  rw [forwardProduct,forwardClock,Change.labels,Change.clock,Homeomorph.symm_apply_apply]
  exact R.product_right p

def Comparable (M : ℝ) : Prop := ∀ r : R.J, ∀ x v : X,
  M⁻¹ * ‖v‖^2 ≤ inducedField S S (R.label r) (R.γ r) x v v ∧
  inducedField S S (R.label r) (R.γ r) x v v ≤ M * ‖v‖^2

end UnitSlab
end Curvature.Registration
