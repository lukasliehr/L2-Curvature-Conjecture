import Curvature.Aggregation.AssembledError.Record
import Curvature.Aggregation.SignedPrefix.Basic
import Curvature.Strategy.Provisional.Phases

/-!
# Products with signed phases from the earlier data

For `st:zp-s147:errors`. A transported datum with `1/2 ≤ n ≤ 1`, a signed prefix, and a framed
product with a signed phase pair have the product and the phases of the error record. The slab,
the phases and hence the errors are the given ones.
-/

open Set
noncomputable section

namespace Curvature.Aggregation.AssembledError.PhaseProduct

open Dispersive.Rays (TransportedDatum)
open Optical.Lapse (Framed)
open Strategy.Provisional (PhasePair)

variable {S : ℝ}

/-- The product and the phases of a transported datum. -/
def ofDatum (T : TransportedDatum S)
    (hn : ∀ t ∈ Icc 0 S, ∀ x, T.slab.n (t,x) ∈ Icc (1/2 : ℝ) 1) : PhaseProduct S where
  pos := T.pos
  le_one := T.le_one
  slab := T.slab
  lapse := hn
  u := T.u
  smooth := T.smooth
  equation := T.equation
  regular := T.regular

/-- The product and the phases of a signed prefix. -/
def ofPrefix {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {η : ℝ} (X : SignedPrefix C S η) :
    PhaseProduct S := ofDatum X.datum X.lapse

/-- The product and the phases of a framed product with a signed phase pair. -/
def ofPair {B : Framed S} (Q : PhasePair B) (hS : S ≤ 1)
    (hn : ∀ t ∈ Icc 0 S, ∀ x, B.n (t,x) ∈ Icc (1/2 : ℝ) 1) : PhaseProduct S where
  pos := B.length
  le_one := hS
  slab := B.product
  lapse := hn
  u := Q.u
  smooth := Q.smooth
  equation := Q.equation
  regular := Q.regular

theorem ofPair_fields {B : Framed S} (Q : PhasePair B) (hS : S ≤ 1)
    (hn : ∀ t ∈ Icc 0 S, ∀ x, B.n (t,x) ∈ Icc (1/2 : ℝ) 1) :
    (ofPair Q hS hn).slab = B.product ∧ (ofPair Q hS hn).u = Q.u := ⟨rfl,rfl⟩

end Curvature.Aggregation.AssembledError.PhaseProduct
