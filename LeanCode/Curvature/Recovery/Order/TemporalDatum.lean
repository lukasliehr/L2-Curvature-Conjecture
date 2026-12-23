import Curvature.Recovery.Order.SpatialEndpoints
import Curvature.Recovery.ProductData
import Curvature.Recovery.TemporalVector

/-!
# Data for the inverse of the temporal connection

Definition `st:fd176-1:data`. The datum is a spatial datum with `C_low = C₀` whose geometry on the
cut `I` is a framed product. It has the bound of the acceleration in `L²`, the scalar estimates
(LB2) on every leaf, and the bounds for `v = (d(Tn),Tq)`. In the normal chart of the spatial datum
the leaf metrics are comparable to the Euclidean metric with the constant 2, so the geometry is a
framed product exactly when the lapse has its values in `[1/2,1]`. All slice norms are Borel
functions of time.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Setting)
open Connection.Temporal (ProductChart)
open Harmonic (X)
open Optical.NormalData (Event)

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) (K : ClosedCut J)

/-- The boost entries `v_b = d(Tn)` of the array `v`. -/
def boostField (C : Setting I g t) (p : M) (i : Fin 3) : ℝ := temporalVector C p (.inl i)

theorem boostField_smooth (C : Setting I g t) : SmoothArray I (boostField C) :=
  fun i => temporalVector_smooth C (.inl i)

/-- **Definition** `st:fd176-1:data`. The data for `v = temporalVector C` at the order `m` and the
size `η`, on the cut `K`. The text has `K = h.whole`. The numbers `V_j(v)` and `V_j` are
`h.sizeV K (temporalVector C) j` and `h.sizeV₀ K j`. By `SpatialDatum.framed_product` the condition
`lapse` says that the geometry on the cut is a framed product. -/
structure TemporalDatum (Q : ProductChart C (J.carrier ×ˢ univ)) (B : Cartan.Potential I M)
    (Λ : SpatialConstants) (m : ℕ) (η : ℝ) : Prop extends SpatialDatum h K Q B Λ m η where
  common : Λ.low = Λ.zero
  lapse : ∀ (s : K.interval) x,
    Curvature.lapse I g t (j (K.interval.inclusion K.subset s) x) ∈ Icc (1/2) 1
  acceleration : ∀ s, (h.over K).slice 2 (accelerationField C) s ≤ ENNReal.ofReal (Λ.zero * η)
  /-- (LB2) -/
  bounds : ∀ s : K.interval, ScalarBounds
    (C.spatial (h.level (K.interval.inclusion K.subset s)))
    (spatialFrame C (h.level (K.interval.inclusion K.subset s))) Λ.scalar
  six : ∀ s, (h.over K).slice 6 (temporalVector C) s < ⊤
  two : ∀ s, (h.over K).slice 2 (grad C (temporalVector C)) s < ⊤
  boost : ∀ s, (h.over K).meet (boostField C) [2,3] s ≤ ENNReal.ofReal (Λ.zero * η)
  vector : ∀ i, 1 ≤ i → i < m →
    h.sizeV K (temporalVector C) i ≤ ENNReal.ofReal (Λ.step i * η) * h.sizeQ K B η m i

/-! ### Profiles -/

variable {κ : Type*} [Fintype κ] {U : M → κ → ℝ} {Ω : Set Event}

/-- The slice norms of smooth arrays are Borel functions of time, also at the caps. The chart shows
that the slab is second countable. -/
theorem FramedSlab.profile (Q : ProductChart C Ω) (hU : SmoothArray I U) (p : ℝ≥0∞) :
    Measurable ((h.over K).slice p U) := by
  borelize M
  have := Q.embedding.secondCountableTopology
  exact h.measurable_over K hU p

/-- The profiles of the intersection norms. -/
theorem FramedSlab.profile_meet (Q : ProductChart C Ω) (hU : SmoothArray I U) (ps : List ℝ≥0∞) :
    Measurable ((h.over K).meet U ps) := by
  induction ps with
  | nil => exact measurable_const
  | cons p ps ih => exact (h.profile K Q hU p).add ih

/-! ### The framed product -/

/-- A product chart over an equal set of coordinates. -/
theorem exists_chart {Ω Ω' : Set Event} (e : Ω = Ω') (Q : ProductChart C Ω) :
    ∃ Q' : ProductChart C Ω', Q'.map = Q.map ∧ Q'.h = Q.h := by
  subst e
  exact ⟨Q,rfl,rfl⟩

variable {h K} {Q : ProductChart C (J.carrier ×ˢ univ)} {B : Cartan.Potential I M}
  {Λ : SpatialConstants} {m : ℕ} {η : ℝ}

/-- On a whole closed interval the geometry of a spatial datum is a framed product exactly when the
lapse has its values in `[1/2,1]`. The normal chart is then the global chart of a framed product
with the constant 2. -/
theorem SpatialDatum.framed_product (F : SpatialDatum h K Q B Λ m η)
    (hJ : J.carrier = Icc K.left K.right) :
    ((∀ (s : K.interval) x, lapse I g t (j (K.interval.inclusion K.subset s) x) ∈ Icc (1/2) 1) →
      ∃ P' : FramedProduct C K.left K.right 2, P'.chart.map = Q.map) ∧
    ∀ c, FramedProduct C K.left K.right c →
      ∀ (s : K.interval) x, lapse I g t (j (K.interval.inclusion K.subset s) x) ∈ Icc (1/2) 1 := by
  refine ⟨fun hn => ?_,fun c P' s x => P'.lapse_range _⟩
  obtain ⟨Q',hQ,hm⟩ := exists_chart (congrArg (· ×ˢ (univ : Set X)) hJ) Q
  have hw : K.right - K.left ≤ 1 := by
    have hl := h.length
    rw [hJ,Real.volume_Icc] at hl
    exact ENNReal.ofReal_le_one.mp hl
  refine ⟨.ofChart F.long hw Q' h.vacuum h.coulomb (fun p => ?_) one_le_two fun s hs x v => ?_,hQ⟩
  · have hp : t p ∈ J.carrier := Q.clock p ▸ (Q.mem p).1
    let s : K.interval := ⟨t p,hJ.subset hp⟩
    obtain ⟨x,hx⟩ : p ∈ range (j (K.interval.inclusion K.subset s)) := by
      rw [(h.level _).full]
      rfl
    exact hx ▸ hn s x
  · rw [hm]
    exact F.comparable s (hJ.superset hs) x v

/-! ### Dependence on the order and on the parameters -/

/-- A spatial datum is a datum of every lower order `i ≥ 1`. -/
theorem SpatialDatum.lower_order (F : SpatialDatum h K Q B Λ m η) {i : ℕ} (h₁ : 1 ≤ i)
    (hi : i ≤ m) : SpatialDatum h K Q B Λ i η :=
  { F with
    order := h₁
    finite := ⟨(h.sizeN_mono hi).trans_lt F.finite.1,(h.sizeD_mono η hi).trans_lt F.finite.2⟩
    lower := fun k hk hk' => F.lower k hk (hk'.trans_le hi) }

/-- Only the numbers `C₀, C_low, C_sc` and `C_i` with `1 ≤ i < m` occur in a spatial datum. -/
theorem SpatialDatum.congr {Λ' : SpatialConstants} (F : SpatialDatum h K Q B Λ m η)
    (h₀ : Λ'.zero = Λ.zero) (h₁ : Λ'.low = Λ.low) (h₂ : Λ'.scalar = Λ.scalar)
    (hs : ∀ i, 1 ≤ i → i < m → Λ'.step i = Λ.step i) : SpatialDatum h K Q B Λ' m η where
  order := F.order
  positive := F.positive
  small := F.small
  long := F.long
  comparable := F.comparable
  normalized := F.normalized
  leaf := h₁ ▸ F.leaf
  inputs := h₂ ▸ F.inputs
  finite := F.finite
  initial := h₀ ▸ F.initial
  fields := h₁ ▸ F.fields
  temporal := h₁ ▸ F.temporal
  lower i hi hi' := hs i hi hi' ▸ F.lower i hi hi'

/-- Only the numbers `C₀, C_sc` and `C_i` with `1 ≤ i < m` occur in a temporal datum. -/
theorem TemporalDatum.congr {Λ' : SpatialConstants} (F : TemporalDatum h K Q B Λ m η)
    (h₀ : Λ'.zero = Λ.zero) (h₁ : Λ'.low = Λ'.zero) (h₂ : Λ'.scalar = Λ.scalar)
    (hs : ∀ i, 1 ≤ i → i < m → Λ'.step i = Λ.step i) : TemporalDatum h K Q B Λ' m η where
  toSpatialDatum := F.toSpatialDatum.congr h₀ (h₁.trans (h₀.trans F.common.symm)) h₂ hs
  common := h₁
  lapse := F.lapse
  acceleration := h₀ ▸ F.acceleration
  bounds := h₂ ▸ F.bounds
  six := F.six
  two := F.two
  boost := h₀ ▸ F.boost
  vector i hi hi' := hs i hi hi' ▸ F.vector i hi hi'

end Slab

/-! ### All data with fixed parameters -/

set_option linter.checkUnivs false in
/-- A datum of `st:fd176-1:data` of the order `m` with the parameters `Λ`, with its spaces. -/
structure TemporalModel (Λ : SpatialConstants) (m : ℕ) extends
    SpatialModel.{u₁,u₂,u₃,u₄} Λ m where
  temporal : TemporalDatum h K chart B Λ m η

set_option linter.checkUnivs false in
/-- A datum of `st:fd176-1:data` and one of its times. -/
structure TemporalLeaf (Λ : SpatialConstants) (m : ℕ) extends
    SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m where
  temporal : TemporalDatum h K chart B Λ m η

/-- The leaf of a datum at one time. -/
def TemporalModel.leafAt {Λ : SpatialConstants} {m : ℕ} (D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m)
    (s : D.K.interval) : TemporalLeaf.{u₁,u₂,u₃,u₄} Λ m := ⟨⟨D.toSpatialModel,s⟩,D.temporal⟩

end Curvature.Recovery
