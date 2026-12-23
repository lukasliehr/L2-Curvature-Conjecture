import Curvature.Recovery.Order.LeafArrays
import Curvature.Recovery.Order.LeafCalculus
import Curvature.Recovery.Order.Weights

/-!
# All data of spatial recovery with fixed parameters

The constants of the lemmas after `st:fd175-1:spatial-data` depend only on the parameters `Λ` and
the order `m`. A `SpatialModel Λ m` is a datum with all its spaces, and a `SpatialLeaf Λ m` is a
datum with one of its times. A bound `f ≲ g` over the type `SpatialLeaf Λ m` therefore has one
constant for all data and all their leaves. The scalar inputs give such bounds for smooth arrays:
a norm in `L⁶` is bounded by the norm in `L²` of the next jet, and the norm in `L³` follows by
interpolation.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Level Setting)
open Connection.Temporal (ProductChart)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Harmonic (X volumeMeasure)
open Leafwise (Regular size)
open Optical.FixedFace (Dominated)

set_option linter.checkUnivs false in
/-- A datum of `st:fd175-1:spatial-data` of the order `m` with the parameters `Λ`, together with
its spaces, its size `η`, its cut of the time interval and its global normal chart. -/
structure SpatialModel (Λ : SpatialConstants) (m : ℕ) where
  {E : Type u₁}
  {H : Type u₂}
  {M : Type u₃}
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [topH : TopologicalSpace H]
  [topM : TopologicalSpace M]
  [charted : ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
  [manifold : IsManifold I ∞ M]
  {g : BilinearField I M}
  {t : M → ℝ}
  C : Setting I g t
  {J : Time.Interval}
  {P : J → Type u₄}
  [topP : ∀ s, TopologicalSpace (P s)]
  [chartedP : ∀ s, ChartedSpace X (P s)]
  [manifoldP : ∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)]
  [countableP : ∀ s, SecondCountableTopology (P s)]
  [measurableP : ∀ s, MeasurableSpace (P s)]
  [borelP : ∀ s, BorelSpace (P s)]
  {j : ∀ s, P s → M}
  h : FramedSlab C J P j
  K : ClosedCut J
  chart : ProductChart C (J.carrier ×ˢ univ)
  B : Cartan.Potential I M
  η : ℝ
  datum : SpatialDatum h K chart B Λ m η

attribute [instance] SpatialModel.normed SpatialModel.inner SpatialModel.finite SpatialModel.topH
  SpatialModel.topM SpatialModel.charted SpatialModel.manifold SpatialModel.topP
  SpatialModel.chartedP SpatialModel.manifoldP SpatialModel.countableP SpatialModel.measurableP
  SpatialModel.borelP

set_option linter.checkUnivs false in
/-- A datum and one of the times of its cut. -/
structure SpatialLeaf (Λ : SpatialConstants) (m : ℕ) extends SpatialModel.{u₁,u₂,u₃,u₄} Λ m where
  s : K.interval

namespace SpatialLeaf

variable {Λ : SpatialConstants} {m : ℕ} (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m)

/-- The time in the larger interval. -/
abbrev time : x.J := x.K.interval.inclusion x.K.subset x.s

/-- The leaf. -/
abbrev leaf : Type u₄ := x.P x.time

/-- The parametrization of the leaf. -/
abbrev map : x.leaf → x.M := x.j x.time

theorem level : Level x.I 𝓘(ℝ,X) x.t x.time.val x.map := x.h.level x.time

/-- The volume measure of the leaf. -/
abbrev measure : Measure x.leaf := volumeMeasure (x.C.spatial x.level)

theorem inputs : SpatialInputs (x.C.spatial x.level) (spatialFrame x.C x.level) Λ.scalar :=
  x.datum.inputs x.time

variable {κ : Type*} [Fintype κ]

/-- The norm of an array on the leaf. -/
def norm (p : ℝ≥0∞) (U : x.M → κ → ℝ) : ℝ≥0∞ := (x.h.over x.K).slice p U x.s

/-- The budgets `Q_i`, with `Q_i = D_i` for `i < m` and `Q_m = S`. -/
def Q (i : ℕ) : ℝ≥0∞ := x.h.sizeQ x.K x.B x.η m i

/-! ### The arrays of the datum -/

/-- `A` -/
abbrev A : x.M → Fin 3 × Fin 4 × Fin 4 → ℝ := spatialField x.C
/-- `A₀` -/
abbrev A₀ : x.M → Unit × Fin 4 × Fin 4 → ℝ := temporalField x.C
/-- `𝐑` -/
abbrev R : x.M → (Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ := curvatureField x.C
/-- `a` -/
abbrev a : x.M → Fin 3 → ℝ := accelerationField x.C
/-- `k` -/
abbrev k : x.M → Fin 3 × Fin 3 → ℝ := secondField x.C
/-- `q` -/
abbrev q : x.M → Fin 3 × Fin 3 → ℝ := rotationField x.C
/-- `B` -/
abbrev B' : x.M → Fin 3 × Fin 4 × Fin 4 → ℝ := matrices x.B.B
/-- `TA` -/
abbrev TA : x.M → Fin 3 × Fin 4 × Fin 4 → ℝ := Recovery.time x.C x.A
/-- `TB` -/
abbrev TB : x.M → Fin 3 × Fin 4 × Fin 4 → ℝ := Recovery.time x.C x.B'
/-- `E₀` -/
abbrev E₀ : x.M → Fin 3 × Fin 4 × Fin 4 → ℝ := curlError x.C x.B.B

theorem smooth_A : SmoothArray x.I x.A := (fields_smooth x.C).1
theorem smooth_A₀ : SmoothArray x.I x.A₀ := (fields_smooth x.C).2.1
theorem smooth_R : SmoothArray x.I x.R := (fields_smooth x.C).2.2.2.1
theorem smooth_a : SmoothArray x.I x.a := (fields_smooth x.C).2.2.2.2.1
theorem smooth_k : SmoothArray x.I x.k := secondField_smooth x.C
theorem smooth_q : SmoothArray x.I x.q := (notation_smooth x.C).2.1
theorem smooth_B' : SmoothArray x.I x.B' := fun a => x.B.smooth a.1 a.2.1 a.2.2
theorem smooth_TA : SmoothArray x.I x.TA := x.smooth_A.time
theorem smooth_TB : SmoothArray x.I x.TB := x.smooth_B'.time
theorem smooth_E₀ : SmoothArray x.I x.E₀ := curlError_smooth x.C x.B.smooth

/-! ### The budgets -/

theorem Q_lt_top (i : ℕ) : x.Q i < ⊤ := x.datum.budget_lt_top i

theorem eta_le_Q (i : ℕ) : ENNReal.ofReal x.η ≤ x.Q i := x.h.le_sizeQ i

theorem Q_mono {i i' : ℕ} (h : i ≤ i') : x.Q i ≤ x.Q i' := x.h.sizeQ_mono x.K x.B x.η m h

theorem Q_top : x.Q m = x.h.sizeN x.K x.B m + x.h.sizeD x.K x.η m := x.h.sizeQ_top

theorem Q_of_lt {i : ℕ} (h : i < m) : x.Q i = x.h.sizeD x.K x.η i := x.h.sizeQ_lt h

end SpatialLeaf

end Curvature.Recovery
