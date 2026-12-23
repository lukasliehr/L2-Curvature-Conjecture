import Curvature.Aggregation.PreparedPrefix.Choices

/-!
# The fields of a prepared selected prefix

Definition `st:zp-s147:prefix-fields`. The datum is an input `X` of `st:zp-s147:prefix-data` of the
size `η = C₀Mε`, and `E` contains the parameters of the two fields. A preparation with the bound
`B ≥ 1` consists of a signed prefix for each of the increasing branches `u₋` and `-u₊(t,x,-ω)`, with
the original cap and its sign, the product, the transported charts and the cap systems of `X`, of
the four fields of `st:p1-pullback:domain` for both prefixes, and of the physical error input on the
branch `u₋` with the numbers `M,C₀,ε`, the same prefix, adapted frame, chart size and exterior
sequence. The signed inequality is not a field.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event Sign minus plus)
open PrefixData (Choices Input agree_area agree_face agree_fields agree_jet)
open Strategy.Provisional (LabelCharts UniformDatum planeCoordinates zero_time)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {b : PrefixData.CapBounds} {C : Choices p b} {μ : Multipliers C.low} {ε : ℝ}

/-! ### The signed prefixes of an input -/

/-- The signed prefix `Z` belongs to the input `X` and the increasing branch `σ`. It has the
original cap with its sign, the product with both phases, the projection bases and the cap systems
of `X`, and the graph charts which are transported from these projections. -/
def PrefixData.Base.Selects (X : Input.{u} C μ ε) (σ : Sign)
    (Z : SignedPrefix C.signed X.S X.record.q.η) : Prop :=
  ∃ (Λ : ℝ) (h : UniformDatum X.T Λ) (L : LabelCharts h), L.plane = X.plane ∧
    X.IsSigned L C.cap.one_le_K C.cap.system σ Z

/-! ### The definition -/

/-- **Definition** `st:zp-s147:prefix-fields`. The parameters `E` are fixed before the multipliers
and the input `X`. Every estimate constant without an index is at most `B`, and the indexed bounds,
the bases and all tests are those of `E`. -/
structure PrefixFields (E : FieldChoices C) (X : Input.{u} C μ ε) (B : ℝ) where
  bound : E.IsBound B
  /-- Field (1), the signed prefixes of the branches `u₋` and `-u₊(t,x,-ω)` on the data of `X`. -/
  signed : Sign → SignedPrefix C.signed X.S X.record.q.η
  selects : ∀ σ, X.Selects σ (signed σ)
  /-- Field (1), the four fields of the prepared domain for all `p,j`, macrocaps and orders. -/
  domain : ∀ σ, PreparedData E.prepared (signed σ)
  /-- Field (4), the physical error input at `(M,C₀,ε)` with the branch `u₋`. -/
  physical : PhysicalData E.physical X.S X.record.q.η
  numbers_eq : physical.M = μ.M ∧ physical.C₀ = μ.C₀ ∧ physical.ϵ = ε
  /-- The cap, the product, the charts and the cap systems are those of field (1). -/
  prefix_eq : physical.toSignedPrefix = signed minus
  /-- The adapted frame and the number `h_br` of the angular fields are those of field (1). -/
  frame_eq : physical.frame.E = (domain minus).frame.E
  distortion_eq : physical.distortion = (domain minus).h
  /-- The dyadic sequence of the physical input satisfies all exterior bounds of field (1). -/
  exterior : (signed minus).ExteriorField E.prepared.Ke physical.E

end Curvature.Aggregation
