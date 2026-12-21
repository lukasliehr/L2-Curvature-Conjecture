import Curvature.Cartan.Slab
import Curvature.Extension.Reference
import Curvature.Introduction.Development.Slabs.Basic

/-!
# Common unit reference geometry

The two signs in `st:global-maximal:reference` and
`st:fm188-1:signed-reference` refer to the actual clock. The
terminal sign uses the interval from minus one to zero. The same
time fibres, charts, metric, clock and oriented frame are used by
the maximal and Cartan slab structures.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion)
open Extension.Classical (Choices Setup ReferenceData)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
universe u

namespace UnitTime

def left (terminal : Bool) : ℝ := if terminal then -1 else 0
def right (terminal : Bool) : ℝ := if terminal then 0 else 1
def sign (terminal : Bool) : ℝ := if terminal then -1 else 1

variable (terminal : Bool)

theorem lt : left terminal < right terminal := by
  cases terminal <;> norm_num [left,right]

def domain : Time.Domain := Time.Domain.closedInterval (lt terminal)

def first : domain terminal :=
  ⟨left terminal,left_mem_Icc.mpr (lt terminal).le⟩

def zero : domain terminal :=
  ⟨0,by change (0:ℝ) ∈ Icc (left terminal) (right terminal)
        cases terminal <;> norm_num [left,right]⟩

def forward : Time.Forward where
  toDomain := domain false
  zero := (zero false).property
  nonneg := fun _ h => h.1
  positive := ⟨1,right_mem_Icc.mpr zero_le_one,zero_lt_one⟩

def cut (s : domain terminal) : Set ℝ :=
  (domain terminal).carrier ∩ {r | 0 ≤ sign terminal * (r - s.val)}

end UnitTime

open UnitTime (domain first zero left right)

/-- The reference carrier is arbitrary. All fields are indexed by
one and the same ambient clock and its full level sets. -/
structure UnitSlab (terminal : Bool) where
  M : Type u
  [topology : TopologicalSpace M]
  [charts : ChartedSpace (EuclideanHalfSpace 4) M]
  [smooth : IsManifold A ∞ M]
  [hausdorff : T2Space M]
  [countable : SecondCountableTopology M]
  g : BilinearField A M
  τ : M → ℝ
  [leafCharts : ∀ s : domain terminal, ChartedSpace X (Leaf (domain terminal) τ s)]
  [leafSmooth : ∀ s : domain terminal, IsManifold S ∞ (Leaf (domain terminal) τ s)]
  C : Connection.Setting A g τ
  slab : MaximalSlab g (domain terminal) τ (left terminal) (right terminal) C.orientation
  cartan : Cartan.ReferenceSlab C (domain terminal) (first terminal) (right terminal)
    (slab.product (first terminal))
  potential : Cartan.Potential A M
  ι : X ≃ₘ^∞⟮S,S⟯ Leaf (domain terminal) τ (zero terminal)

namespace UnitSlab

attribute [instance] topology charts smooth hausdorff countable leafCharts leafSmooth

variable {terminal : Bool} (R : UnitSlab terminal)

instance : MeasurableSpace R.M := borel R.M
instance : BorelSpace R.M := ⟨rfl⟩

abbrev J (_R : UnitSlab terminal) := domain terminal
abbrev Slice (s : R.J) := Leaf R.J R.τ s
abbrev j (s : R.J) := inclusion R.J R.τ s
abbrev γ (s : R.J) := inducedField S A (R.j s) R.g
abbrev k (s : R.J) := (R.slab.level s).second
abbrev n := lapse A R.g R.τ
abbrev T := normal A R.g R.τ
abbrev μ (s : R.J) := R.slab.volume s
abbrev dV := R.slab.spaceVolume
abbrev cap (x : X) := (R.ι x).val

def Y (z : ℝ × X) : R.M := R.slab.product (zero terminal) (z.1,R.ι z.2)

def label (s : R.J) : X ≃ₘ^∞⟮S,S⟯ R.Slice s :=
  R.ι.trans (R.slab.flow (zero terminal) s)

theorem label_val (s : R.J) (x : X) : (R.label s x).val = R.Y (s.val,x) := rfl

theorem label_zero : R.label (zero terminal) = R.ι := by
  ext x
  exact congrArg Subtype.val (R.slab.flow_self (zero terminal) (R.ι x))

theorem cap_time (x : X) : R.τ (R.cap x) = 0 := (R.ι x).property

theorem translated_time (R : UnitSlab true) (x : X) : R.τ (R.cap x) + 1 = 1 := by
  rw [R.cap_time,zero_add]

end UnitSlab

namespace Sharp

variable {c : Choices} {s : Setup c} (D : ReferenceData s)

def metric : BilinearField S X := fun x => D.maximal.g ((4:ℝ) • x)
def second : BilinearField S X := fun x => (4:ℝ) • D.maximal.k ((4:ℝ) • x)

end Sharp

structure UnitSlab.Cap {c : Choices} {s : Setup c} {terminal : Bool}
    (R : UnitSlab terminal) (D : ReferenceData s) : Prop where
  metric : inducedField S S R.ι (R.γ (zero terminal)) = Sharp.metric D
  second : inducedField S S R.ι (R.k (zero terminal)) = Sharp.second D

end Curvature.Registration
