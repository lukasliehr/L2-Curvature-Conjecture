import Curvature.Aggregation.OrientedGram.PairBounds

/-!
# Convergent rows and ordered identities of a prepared pair

Conclusion of Lemma `st:angular:pair-bounds`. A row converges if its density is absolutely
integrable for the product of `dV`, and of each `dμ_t`, with the two restricted Lebesgue measures,
and if its spectral section converges absolutely at every point of the closed slab. The ordered
integrals are then the integrals for the product measure and both iterated integrals, where the
Bochner integral is zero on a section that is not integrable. All rows of the two ordered
identities converge. The identities, the cap fields in `L²(dV)` and their pairing are stated for
the integrals `I` and `I_t` of the pair, and the lemma holds for the pair in both orders.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (pairDensity pairSection)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open OrientedGram
open Slab (side)
open Spectral (Datum angularMul annulus)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace PairDatum

variable (d : PairDatum C κ)

/-! ### Convergent rows -/

/-- The density of `B` is absolutely integrable for the products of `dV` and of every `dμ_t`,
`0 ≤ t ≤ S`, with the two restricted Lebesgue measures, and its spectral section converges
absolutely at every point of the closed slab. The ordered integrals are the integrals for the
product and both iterated integrals. -/
structure ConvergentRow (B : Event → Space × Space → ℂ) : Prop where
  point : ∀ q : Event, q.1 ∈ Icc 0 d.S → Integrable (d.density B q) d.frequencies
  bulk : d.Admissible d.X.dV B
  bulk_orders : d.I B = ∫ w : Event × (Space × Space), d.density B w.1 w.2
      ∂d.X.dV.prod d.frequencies ∧
    d.I B = ∫ q, ∫ z, d.density B q z ∂d.frequencies ∂d.X.dV ∧
    d.I B = ∫ z, ∫ q, d.density B q z ∂d.X.dV ∂d.frequencies
  slice : ∀ t ∈ Icc 0 d.S, Integrable (fun w : Space × (Space × Space) =>
    d.density B (t,w.1) w.2) ((d.X.sliceMeasure t).prod d.frequencies)
  slice_orders : ∀ t ∈ Icc 0 d.S,
    d.It t B = ∫ w : Space × (Space × Space), d.density B (t,w.1) w.2
      ∂(d.X.sliceMeasure t).prod d.frequencies ∧
    d.It t B = ∫ x, ∫ z, d.density B (t,x) z ∂d.frequencies ∂d.X.sliceMeasure t ∧
    d.It t B = ∫ z, ∫ x, d.density B (t,x) z ∂d.X.sliceMeasure t ∂d.frequencies

variable {d}

/-- An absolutely convergent row of `st:p1-adjoint:identity` converges for the pair. -/
theorem _root_.Curvature.Aggregation.OrientedGram.AbsoluteRow.convergent
    {B : Event → Space × Space → ℂ}
    (h : AbsoluteRow d.phase (d.weight 0) (d.weight 1) d.pair.h B) : d.ConvergentRow B := by
  haveI : SFinite d.X.dV := d.physical.1.1
  have h₁ : d.Admissible d.X.dV B := d.admissible_iff.mpr h.bulk
  have h₂ (t : ℝ) (ht : t ∈ Icc 0 d.S) : Integrable (fun w : Space × (Space × Space) =>
      d.density B (t,w.1) w.2) ((d.X.sliceMeasure t).prod d.frequencies) := by
    haveI : SFinite (d.X.sliceMeasure t) :=
      haveI := (PhaseSlab.sliceVolume_properties d.X.datum.slab t).2.2
      inferInstanceAs (SFinite (PhaseSlab.sliceVolume d.X.datum.slab t))
    have h' : (d.X.sliceMeasure t).prod d.frequencies =
        ((d.X.sliceMeasure t).prod MeasureTheory.volume).restrict (univ ×ˢ d.caps) := by
      rw [frequencies_eq,← Measure.prod_restrict,Measure.restrict_univ]
    rw [h']
    exact (h.slice t ht).restrict
  refine ⟨fun q hq => ?_,h₁,⟨d.I_eq h₁,(d.I_eq h₁).trans (integral_prod _ h₁),
    (d.I_eq h₁).trans (integral_prod_symm _ h₁)⟩,h₂,fun t ht => ?_⟩
  · rw [frequencies_eq]
    exact (h.point q ⟨hq,mem_univ _⟩).restrict
  · haveI : SFinite (d.X.sliceMeasure t) :=
      haveI := (PhaseSlab.sliceVolume_properties d.X.datum.slab t).2.2
      inferInstanceAs (SFinite (PhaseSlab.sliceVolume d.X.datum.slab t))
    have h₃ := d.It_eq.2 (d.It_eq.1.mpr (h₂ t ht))
    exact ⟨h₃,h₃.trans (integral_prod _ (h₂ t ht)),h₃.trans (integral_prod_symm _ (h₂ t ht))⟩

variable (d)

/-! ### Another representative -/

/-- The same prefix, scale, macrocap and pair with another Borel representative. -/
def replace (h : Space → ℂ) (hh : Datum ((d.X.system d.pair.j).cell
    ((d.X.system d.pair.j).Ω d.pair.k)) h) : PairDatum C κ where
  S := d.S
  η := d.η
  X := d.X
  Xo := d.Xo
  Yo := d.Yo
  lo := d.lo
  hi := d.hi
  field := d.field
  pair := { d.pair with h := h, datum := hh }

/-! ### The lemma -/

/-- The conclusions of Lemma `st:angular:pair-bounds` for the given order. -/
structure PairBounds : Prop where
  positive : 0 < max (d.gap ^ 2 / (8 * κ.K ^ 2))
    ((C.caps.r - 2 * C.caps.c) ^ 2 / (2 * κ.K ^ 2 * d.Λ))
  /-- The bounds hold on the closed cap product, also where the weights vanish. -/
  lower : ∀ q : Event, q.1 ∈ Icc 0 d.S → ∀ z ∈ d.caps,
    max (d.gap ^ 2 / (8 * κ.K ^ 2)) ((C.caps.r - 2 * C.caps.c) ^ 2 / (2 * κ.K ^ 2 * d.Λ)) ≤
        -Canonical.q d.phase q (unit z.1) (unit z.2) ∧
      -Canonical.q d.phase q (unit z.1) (unit z.2) ≤
        1 - Canonical.s d.phase q (unit z.1) (unit z.2) ^ 2 ∧
      d.X.datum.slab.slice q (Canonical.U d.phase q (unit z.1) (unit z.2)) (d.X.N q (unit z.2)) =
        0
  /-- `‖η_σh₀‖₁ < ∞` and `‖η_σh₀‖₂ ≤ γ_σ` for `σ = ν, ν'`. -/
  weights : ∀ m, eLpNorm (angularMul (d.weight m) d.pair.h) 1 MeasureTheory.volume < ⊤ ∧
    eLpNorm (angularMul (d.weight m) d.pair.h) 2 MeasureTheory.volume ≤ ENNReal.ofReal (d.γ m)
  /-- The first ordered identity. -/
  first : d.I (inputRow d.phase d.F d.F) =
    -(d.It d.S (firstTrace d.phase d.F d.F) - d.It 0 (firstTrace d.phase d.F d.F)) +
      ∑ i, d.I fun q z => firstRow d.phase d.F d.F q z i
  /-- The second ordered identity. -/
  second : (d.I fun q z => firstRow d.phase d.F d.F q z 2) =
    -(d.It d.S (secondTrace d.phase d.F d.F) - d.It 0 (secondTrace d.phase d.F d.F)) +
      ∑ i, d.I fun q z => secondRow d.phase d.F d.F q z i
  /-- The two cap fields are Borel on the closed slab and belong to `L²(dV)`. -/
  fields : ∀ m, Measurable ((side (Icc 0 d.S) Space).restrict (d.capField m)) ∧
    MemLp (d.capField m) 2 d.X.dV
  /-- The input is the pairing of the cap fields, also at every point. -/
  input : (∀ q, pairSection d.phase (d.weight 0) (d.weight 1) d.pair.h (inputRow d.phase d.F d.F)
      q = d.capField 0 q * conj (d.capField 1 q)) ∧
    Integrable (fun q => d.capField 0 q * conj (d.capField 1 q)) d.X.dV ∧
    d.I (inputRow d.phase d.F d.F) = ∫ q, d.capField 0 q * conj (d.capField 1 q) ∂d.X.dV
  /-- Every expanded row converges absolutely. -/
  rows : d.ConvergentRow (inputRow d.phase d.F d.F) ∧
    d.ConvergentRow (firstTrace d.phase d.F d.F) ∧ d.ConvergentRow (secondTrace d.phase d.F d.F) ∧
    (∀ i, d.ConvergentRow fun q z => firstRow d.phase d.F d.F q z i) ∧
    ∀ i, d.ConvergentRow fun q z => secondRow d.phase d.F d.F q z i
  /-- Another Borel representative of the spectral class has the same sections, for every symbol,
  and the same integrals and cap fields. -/
  representative : ∀ (h : Space → ℂ) (hh : Datum ((d.X.system d.pair.j).cell
      ((d.X.system d.pair.j).Ω d.pair.k)) h), d.pair.h =ᵐ[MeasureTheory.volume] h →
    (∀ B q, pairSection d.phase (d.weight 0) (d.weight 1) d.pair.h B q =
      pairSection d.phase (d.weight 0) (d.weight 1) h B q) ∧
    (∀ B, (d.replace h hh).I B = d.I B ∧ ∀ t, (d.replace h hh).It t B = d.It t B) ∧
    ∀ m, (d.replace h hh).capField m = d.capField m ∧ (d.replace h hh).γ m = d.γ m

/-- **Lemma** `st:angular:pair-bounds`. It applies to the pair `d` and to the opposite order
`d.swap`. -/
theorem pair_bounds : d.PairBounds ∧ d.swap.PairBounds := by
  suffices H : ∀ d : PairDatum C κ, d.PairBounds from ⟨H d,H d.swap⟩
  intro d
  have a := d.adjoints
  have a' := d.swap.adjoints
  have hv (m : Fin 2) := d.capField_eq m
  have hc : d.caps = capPairs d.Λ (C.caps.c / √d.Λ) (d.pair.ν 0) (d.pair.ν 1) := d.caps_eq
  have hf (m : Fin 2) : Measurable ((side (Icc 0 d.S) Space).restrict (d.capField m)) ∧
      MemLp (d.capField m) 2 d.X.dV := by
    rw [hv m]
    fin_cases m
    exacts [a.field.2,a'.field.2]
  refine
    { positive := lt_max_of_lt_right a.gap_pos
      lower := fun q hq z hz => ⟨max_le (d.denominator hq hz).1
        (a.gap q ⟨hq,mem_univ _⟩ z (hc ▸ hz)),(d.denominator hq hz).2.1,(d.denominator hq hz).2.2⟩
      weights := fun m => ⟨?_,(d.X.system d.pair.j).weighted_norm (d.centre_mem m) d.pair.datum⟩
      first := a.first.trans (congrArg _ a.first_sum)
      second := a.second.trans (congrArg _ a.second_sum)
      fields := hf
      input := ?_
      rows := ⟨a.input_absolute.convergent,a.first_trace.convergent,a.second_trace.convergent,
        fun i => (a.first_absolute.2 i).convergent,fun i => (a.second_absolute.2 i).convergent⟩
      representative := fun h hh he => ?_ }
  · exact (memLp_one_iff_integrable.mpr (((d.X.system d.pair.j).weighted_datum (d.centre_mem m)
      d.annular_datum).integrable (Spectral.annulus_support d.sizes.1))).2
  · rw [hv 0,hv 1]
    exact ⟨a.input_section,a.input_pairing⟩
  · have hs (B : Event → Space × Space → ℂ) (q : Event) := ((a.change h he).2 B q).1
    have hI (μ : Measure Event) (B : Event → Space × Space → ℂ) :
        CapInputs.pairing d.phase (d.weight 0) (d.weight 1) h μ B =
          CapInputs.pairing d.phase (d.weight 0) (d.weight 1) d.pair.h μ B :=
      integral_congr_ae (.of_forall fun q => (hs B q).symm)
    refine ⟨hs,fun B => ⟨hI _ B,fun t => hI _ B⟩,fun m => ⟨?_,?_⟩⟩
    · rw [hv m,(d.replace h hh).capField_eq m]
      funext q
      fin_cases m
      exacts [((a.change h he).1 q).symm,((a'.change h he).1 q).symm]
    · exact ((d.X.system d.pair.j).γ_congr (d.centre_mem m) d.pair.datum hh he).symm

end PairDatum

end Curvature.Aggregation
