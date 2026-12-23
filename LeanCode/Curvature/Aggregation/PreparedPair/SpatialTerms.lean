import Curvature.Aggregation.AngularSlots.Products
import Curvature.Aggregation.CapTransfer.Contraction

/-!
# The terms of the spatial symbol

The table of Lemma `st:fd137-2:spatial-monomials`. After multiplication by `F` the scalar
`M = g_t(Z+HU,X')/q²` is a sum of eleven terms. Each of them is a numerical factor times the full
metric contraction of a normal monomial `T/q^a` with an array of the first angle, which contains `F`
and at most one of `d, χ, ζ`, an array of the second angle, which contains `X'` and at most one of
`τ', χ', d'`, and one of the outside coefficients `1, k, ℓ`. The monomial has `m` factors from
`D, U, V`, no factor `1-s²` in the denominator, and the degree `ρ = m-2a`.
-/

noncomputable section

namespace Curvature.Aggregation.PreparedPair

open Angular.Assembled (NormalMonomial PairVector)
open CapInputs (CapField OutsideField fieldRank outsideRank)
open CapTransfer (FullContraction)

/-- The eleven terms: the products of `U·X'` with `τ'`, `d`, `d'`, the terms `χ(V,X')`, `χ'(U,X')`,
`χ(V,V)U·X'`, `ζ(V)U·X'`, `k(N,D)U·X'`, `ζ(X')`, `ℓ·X'` and `k(N',X')`. -/
inductive SpatialTerm
  | tau' | d | d' | chi | chi' | chiVV | zetaV | kD | zeta | lapse | kN'
  deriving DecidableEq

namespace SpatialTerm

instance : Fintype SpatialTerm where
  elems := {.tau',.d,.d',.chi,.chi',.chiVV,.zetaV,.kD,.zeta,.lapse,.kN'}
  complete t := by cases t <;> decide

/-- The numerical factors. -/
def coeff : SpatialTerm → ℝ
  | .tau' | .d | .d' | .chi | .lapse => 1
  | .chi' | .kD | .zeta | .kN' => -1
  | .chiVV => -2
  | .zetaV => 2

/-- The coefficient in the array of the first angle, in front of `F`. -/
def first : SpatialTerm → List CapField
  | .d => [.d]
  | .chi | .chiVV => [.chi]
  | .zetaV | .zeta => [.zeta]
  | .tau' | .d' | .chi' | .kD | .lapse | .kN' => []

/-- The coefficient in the array of the second angle, in front of `X'`. -/
def second : SpatialTerm → List CapField
  | .tau' => [.tau]
  | .d' => [.d]
  | .chi' => [.chi]
  | .d | .chi | .chiVV | .zetaV | .kD | .zeta | .lapse | .kN' => []

/-- The outside coefficient. -/
def outside : SpatialTerm → List OutsideField
  | .kD | .kN' => [.k]
  | .lapse => [.acc]
  | .tau' | .d | .d' | .chi | .chi' | .chiVV | .zetaV | .zeta => []

/-- The number of output slots of the monomial. -/
def slots : SpatialTerm → ℕ
  | .tau' | .d | .d' | .chi | .chi' | .kN' => 1
  | .chiVV | .kD => 3
  | .zetaV => 2
  | .zeta | .lapse => 0

/-- The normal monomials `U/q²`, `V/q²`, `V⊗V⊗U/q³`, `V⊗U/q²`, `D⊗U⊗N/q²`, `1/q` and `N'/q`,
without internal pairings. -/
def monomial : (t : SpatialTerm) → NormalMonomial t.slots
  | .tau' | .d | .d' | .chi' => ⟨[],[],![.U],2,0⟩
  | .chi => ⟨[],[],![.V],2,0⟩
  | .chiVV => ⟨[],[],![.V,.V,.U],3,0⟩
  | .zetaV => ⟨[],[],![.V,.U],2,0⟩
  | .kD => ⟨[],[],![.D,.U,.N],2,0⟩
  | .zeta | .lapse => ⟨[],[],![],1,0⟩
  | .kN' => ⟨[],[],![.N'],1,0⟩

/-- The metric contractions. The scalars `d, d', τ'` leave the pair `U·X'`. In `χ(V,X')`,
`χ'(U,X')` and `k(N',X')` the output is inserted in the first slot and `X'` in the second. In
`χ(V,V)` the outputs `1,2` are inserted and the output `3` is paired with `X'`, in `ζ(V)` the output
`1` is inserted and `2` is paired with `X'`, and in `k(N,D)` the outputs `3,1` are inserted and `2`
is paired with `X'`. Without output `ζ` and `ℓ` are paired with `X'`. -/
def contraction : (t : SpatialTerm) →
    FullContraction t.slots (fieldRank 0 t.first) (fieldRank 1 t.second) (outsideRank t.outside)
  | .tau' => ⟨1,fun _ => 0,by decide⟩
  | .d => ⟨1,fun _ => 0,by decide⟩
  | .d' => ⟨1,fun _ => 0,by decide⟩
  | .chi => ⟨2,Sum.elim (fun _ => 0) (Sum.elim ![0,1] (Sum.elim (fun _ => 1) ![])),by decide⟩
  | .chi' => ⟨2,Sum.elim (fun _ => 0) (Sum.elim ![] (Sum.elim ![0,1,1] ![])),by decide⟩
  | .chiVV => ⟨3,Sum.elim ![0,1,2] (Sum.elim ![0,1] (Sum.elim (fun _ => 2) ![])),by decide⟩
  | .zetaV => ⟨2,Sum.elim ![0,1] (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) ![])),by decide⟩
  | .kD => ⟨3,Sum.elim ![1,2,0] (Sum.elim ![] (Sum.elim (fun _ => 2) ![0,1])),by decide⟩
  | .zeta => ⟨1,fun _ => 0,by decide⟩
  | .lapse => ⟨1,fun _ => 0,by decide⟩
  | .kN' => ⟨2,Sum.elim (fun _ => 0) (Sum.elim ![] (Sum.elim (fun _ => 1) ![0,1])),by decide⟩

/-- The five rows of the table: the outside coefficient, the coefficient attached to `F`, the one
attached to `X'`, and the degree. The first two rows have two and three alternatives. -/
def table : Fin 5 → List (List OutsideField × List CapField × List CapField × ℤ)
  | 0 => [([],[.d],[],-3),([],[.chi],[],-3)]
  | 1 => [([],[],[.chi],-3),([],[],[.d],-3),([],[],[.tau],-3)]
  | 2 => [([],[.zeta],[],-2)]
  | 3 => [([.k],[],[],-2)]
  | 4 => [([.acc],[],[],-2)]

/-- The row of a term. -/
def row : SpatialTerm → Fin 5
  | .d | .chi | .chiVV => 0
  | .tau' | .d' | .chi' => 1
  | .zetaV | .zeta => 2
  | .kD | .kN' => 3
  | .lapse => 4

/-- The number `m` of factors from `D, U, V`, the exponents `a` of `q` and `b = 0` of `1-s²`, and
the degree `ρ = m-2a`. -/
theorem counts (t : SpatialTerm) : t.monomial.b = 0 ∧
    t.monomial.power = t.monomial.small - 2 * t.monomial.a ∧
    (t.monomial.small,t.monomial.a,t.monomial.power) =
      match t with
      | .tau' | .d | .d' | .chi' | .chi => (1,2,-3)
      | .chiVV => (3,3,-3)
      | .zetaV | .kD => (2,2,-2)
      | .zeta | .lapse | .kN' => (0,1,-2) := by
  cases t <;> decide

/-- Every term belongs to its row of the table. -/
theorem mem_table : (t : SpatialTerm) →
    (t.outside,t.first,t.second,t.monomial.power) ∈ table t.row
  | .d | .chi' | .zetaV | .zeta | .kD | .kN' | .lapse => List.Mem.head _
  | .chi | .chiVV | .d' => List.Mem.tail _ (List.Mem.head _)
  | .tau' => List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

end SpatialTerm
end Curvature.Aggregation.PreparedPair
