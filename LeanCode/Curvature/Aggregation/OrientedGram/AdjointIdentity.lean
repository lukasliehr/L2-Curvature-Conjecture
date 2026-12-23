import Curvature.Aggregation.CapInputs.Amplitude
import Curvature.Aggregation.OrientedGram.CapFields
import Curvature.Aggregation.OrientedGram.PairFlux
import Curvature.Optical.HessianProjection.AngleFunctions

/-!
# Both null adjoints on the ordered physical product

Lemma `st:p1-adjoint:identity`. On `[0,S] × ℝ³` with a smooth lapse, smooth slice metrics and a
jointly smooth increasing-time phase, let `f_ω = χ₀ τ (b-1)^p` with `χ₀` supported over a compact
set, and let two caps of radius `c_*/√Λ` about `ν, ν'` satisfy `√Λ|ν - ν'| ≥ r_* > 2c_*` and the
lower chord bound for the normals. Then `-q ≥ (r_* - 2c_*)²/(2K²Λ) > 0` on the product of the
annular caps, and the integrals of the two inputs `aa'FG` and `c₊F U(G)` are the differences of
their traces on the two faces plus the expanded bulk terms. All rows and all summands converge
absolutely. The bounds `S ≤ 1` and `1/2 ≤ n ≤ 1` and the upper chord bound are not needed.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Angular (Space Sphere)
open CapInputs (pairDensity pairSection pairing traceAmplitude traceAmplitude_joint)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Optical.PhaseSlab (slabVolume sliceVolume)
open Slab (side)
open Spectral (angularMul annulus)

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}

/-! ### The hypotheses -/

/-- The hypotheses of the lemma on the scale `Λ`, the constants `c_*, r_*, K`, the ordered pair of
centres with the lower chord bound on the union of the two caps, and on the spectral data. -/
structure OrderedCaps (P : SpherePhase D) (Λ c r K : ℝ) (ν ν' : Sphere) (η η' : Sphere → ℝ)
    (v : Space → ℂ) : Prop where
  one_le : 1 ≤ Λ
  pos : 0 < c
  aperture : 2 * c < r
  one_le_K : 1 ≤ K
  separated : r ≤ √Λ * ‖ν.val - ν'.val‖
  chord : ∀ q ∈ side (Icc 0 S) Space,
    ∀ α ∈ {α : Sphere | ‖α.val - ν.val‖ ≤ c / √Λ} ∪ {α | ‖α.val - ν'.val‖ ≤ c / √Λ},
    ∀ β ∈ {α : Sphere | ‖α.val - ν.val‖ ≤ c / √Λ} ∪ {α | ‖α.val - ν'.val‖ ≤ c / √Λ},
      K⁻¹ * ‖α.val - β.val‖ ≤ Canonical.gap P q α β
  weights : CapWeights Λ (c / √Λ) ν ν' η η' v

/-- The complex symbol `f_ω = χ₀ τ (b-1)^p`. -/
def cutFamily (P : SpherePhase D) (χ₀ : Event → ℝ) (p : ℕ) (q : Event) (θ : Sphere) : ℂ :=
  (traceAmplitude P χ₀ p q θ : ℂ)

/-! ### Absolute convergence -/

/-- A row is absolutely integrable for the product of `dξ dξ'` with `dμ₄` and with every `dμ_t`, its
frequency sections converge absolutely at every point of the closed slab, and its integrals are the
product integrals and agree in both iterated orders. -/
structure AbsoluteRow (P : SpherePhase D) (η η' : Sphere → ℝ) (v : Space → ℂ)
    (B : Event → Space × Space → ℂ) : Prop where
  point : ∀ q ∈ side (Icc 0 S) Space, Integrable (pairDensity P η η' v B q)
  bulk : Integrable (fun p : Event × (Space × Space) => pairDensity P η η' v B p.1 p.2)
    ((slabVolume D).prod volume)
  bulk_section : Integrable (pairSection P η η' v B) (slabVolume D)
  bulk_orders : pairing P η η' v (slabVolume D) B =
      ∫ p, pairDensity P η η' v B p.1 p.2 ∂(slabVolume D).prod volume ∧
    pairing P η η' v (slabVolume D) B = ∫ z, ∫ q, pairDensity P η η' v B q z ∂slabVolume D
  slice : ∀ t ∈ Icc 0 S, Integrable (fun p : Space × (Space × Space) =>
    pairDensity P η η' v B (t,p.1) p.2) ((sliceVolume D t).prod volume)
  slice_section : ∀ t ∈ Icc 0 S,
    Integrable (fun x => pairSection P η η' v B (t,x)) (sliceVolume D t)
  slice_orders : ∀ t ∈ Icc 0 S, pairing P η η' v ((sliceVolume D t).map (Prod.mk t)) B =
      ∫ p, pairDensity P η η' v B (t,p.1) p.2 ∂(sliceVolume D t).prod volume ∧
    pairing P η η' v ((sliceVolume D t).map (Prod.mk t)) B =
      ∫ z, ∫ x, pairDensity P η η' v B (t,x) z ∂sliceVolume D t

section Rows

variable {P : SpherePhase D} {Λ δ : ℝ} {ν ν' : Sphere} {η η' : Sphere → ℝ} {v : Space → ℂ}
    {K₀ : Set Space} {B : Event → Space × Space → ℂ}

theorem PairSymbol.absolute
    (hB : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν') B)
    (w : CapWeights Λ δ ν ν' η η' v) (hK : IsCompact K₀) : AbsoluteRow P η η' v B := by
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hB.physical (P := P) w hK
  obtain ⟨⟨-,h₄⟩,h₅⟩ := hB.frequencies (P := P) w hK
  have e (t : ℝ) : MeasurableEmbedding (Prod.mk t : Space → Event) :=
    MeasurableEmbedding.prodMk_left t MeasurableEmbedding.id
  have h₆ (t) (ht : t ∈ Icc 0 S) : Integrable (fun p : Space × (Space × Space) =>
      pairDensity P η η' v B (t,p.1) p.2) ((sliceVolume D t).prod volume) := by
    haveI := (PhaseSlab.sliceVolume_properties D t).2.2
    have h := (h₃ t ht).1
    have hp : ((sliceVolume D t).map (Prod.mk t)).prod (volume : Measure (Space × Space)) =
        ((sliceVolume D t).prod volume).map (Prod.map (Prod.mk t) id) := by
      conv_lhs => rw [← Measure.map_id (μ := (volume : Measure (Space × Space)))]
      exact (Measure.map_prod_map _ _ (e t).measurable measurable_id)
    rw [hp] at h
    exact (((e t).prodMap MeasurableEmbedding.id).integrable_map_iff).mp h
  refine ⟨fun q hq => hB.section_integrable w hK hq,h₁,h₂,⟨(integral_prod _ h₁).symm,h₄⟩,h₆,
    fun t ht => (e t).integrable_map_iff.mp (h₃ t ht).2,fun t ht => ⟨?_,(h₅ t ht).2⟩⟩
  haveI := (PhaseSlab.sliceVolume_properties D t).2.2
  exact ((e t).integral_map _).trans (integral_prod _ (h₆ t ht)).symm

/-- The integral of a finite sum of rows is the sum of their integrals. -/
theorem PairSymbol.pairing_sum {n : ℕ} {R : Fin n → Event → Space × Space → ℂ}
    (hR : ∀ i, PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν') (R i))
    (w : CapWeights Λ δ ν ν' η η' v) (hK : IsCompact K₀) :
    (pairing P η η' v (slabVolume D) fun q z => ∑ i, R i q z) =
      ∑ i, pairing P η η' v (slabVolume D) (R i) := by
  have h (i) := (hR i).absolute (P := P) w hK
  have h₁ : ∀ᵐ q ∂slabVolume D, pairSection P η η' v (fun q z => ∑ i, R i q z) q =
      ∑ i, pairSection P η η' v (R i) q := (slabVolume_mem D).mono fun q hq => by
    change ∫ z, pairDensity P η η' v (fun q z => ∑ i, R i q z) q z =
      ∑ i, ∫ z, pairDensity P η η' v (R i) q z
    rw [← integral_finsetSum _ fun i _ => (h i).point q ⟨hq,mem_univ _⟩]
    exact integral_congr_ae (.of_forall fun z => by simp only [pairDensity,Finset.mul_sum])
  exact (integral_congr_ae h₁).trans (integral_finsetSum _ fun i _ => (h i).bulk_section)

end Rows

/-! ### The lemma -/

/-- The conclusions of the lemma for one order of the two caps. Here `𝒫 = 𝒜_ν × 𝒜_ν'`,
`I[B] = ∫ 𝒞[B] dμ₄` and `I_t[B] = ∫ 𝒞[B] dμ_t` with the section integral
`𝒞[B] = ∫_𝒫 e^{iΦ} B w dξ dξ'`. -/
structure NullAdjoints (P : SpherePhase D) (χ₀ : Event → ℝ) (p : ℕ) (Λ c r K : ℝ) (ν ν' : Sphere)
    (η η' : Sphere → ℝ) (v : Space → ℂ) : Prop where
  /-- The lower bound for `-q` on `𝒫`. -/
  gap_pos : 0 < (r - 2 * c) ^ 2 / (2 * K ^ 2 * Λ)
  gap : ∀ q ∈ side (Icc 0 S) Space, ∀ z ∈ capPairs Λ (c / √Λ) ν ν',
    (r - 2 * c) ^ 2 / (2 * K ^ 2 * Λ) ≤ -Canonical.q P q (unit z.1) (unit z.2)
  /-- The sections of a Borel multiplier are Borel on the slab and on the slices, with value zero
  where the absolute integral is infinite, and they are integrals over `𝒫` for the product of the
  two restricted spectral measures. -/
  borel : ∀ B, BorelMultiplier S (capPairs Λ (c / √Λ) ν ν') B →
    Measurable ((side (Icc 0 S) Space).restrict (pairSection P η η' v B)) ∧
    (∀ t ∈ Icc 0 S, Measurable fun x => pairSection P η η' v B (t,x)) ∧
    ∀ q ∈ side (Icc 0 S) Space,
      (Integrable (pairDensity P η η' v B q) ↔ ∫⁻ z, ‖pairDensity P η η' v B q z‖ₑ < ⊤) ∧
      (∫⁻ z, ‖pairDensity P η η' v B q z‖ₑ = ⊤ → pairSection P η η' v B q = 0)
  caps : ∀ B q, pairSection P η η' v B q =
    ∫ z : capAnnulus Λ (c / √Λ) ν × capAnnulus Λ (c / √Λ) ν',
      pairDensity P η η' v B q ((z.1 : Space),(z.2 : Space))
        ∂(annularMeasure Λ (capAnnulus Λ (c / √Λ) ν)).prod
          (annularMeasure Λ (capAnnulus Λ (c / √Λ) ν'))
  /-- `I[aa'FG] = -[I_t[c₊FG]]₀^S + I[c₊((LF)G + F L'G + F U(G) + qF N'G + (τ - Lq/q)FG)]`. -/
  first : pairing P η η' v (slabVolume D) (inputRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p)) =
    -(pairing P η η' v ((sliceVolume D S).map (Prod.mk S))
          (firstTrace P (cutFamily P χ₀ p) (cutFamily P χ₀ p)) -
        pairing P η η' v ((sliceVolume D 0).map (Prod.mk 0))
          (firstTrace P (cutFamily P χ₀ p) (cutFamily P χ₀ p))) +
      pairing P η η' v (slabVolume D) fun q z =>
        ∑ i, firstRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p) q z i
  first_sum : (pairing P η η' v (slabVolume D) fun q z =>
      ∑ i, firstRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p) q z i) =
    ∑ i, pairing P η η' v (slabVolume D) fun q z =>
      firstRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p) q z i
  /-- `I[c₊F U(G)] = -[I_t[C F U(G)]]₀^S + I[C((VF)U(G) + q(NF)U(G) + (LF)U(G) + F U(L'G)
  + F[L',U]G + (τ' - d' - 2L'q/q)F U(G))]`. -/
  second : (pairing P η η' v (slabVolume D) fun q z =>
      firstRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p) q z 2) =
    -(pairing P η η' v ((sliceVolume D S).map (Prod.mk S))
          (secondTrace P (cutFamily P χ₀ p) (cutFamily P χ₀ p)) -
        pairing P η η' v ((sliceVolume D 0).map (Prod.mk 0))
          (secondTrace P (cutFamily P χ₀ p) (cutFamily P χ₀ p))) +
      pairing P η η' v (slabVolume D) fun q z =>
        ∑ i, secondRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p) q z i
  second_sum : (pairing P η η' v (slabVolume D) fun q z =>
      ∑ i, secondRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p) q z i) =
    ∑ i, pairing P η η' v (slabVolume D) fun q z =>
      secondRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p) q z i
  /-- Absolute convergence of the input, of the two traces, of the expanded bulks and of each of
  their summands. -/
  input_absolute : AbsoluteRow P η η' v (inputRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p))
  first_trace : AbsoluteRow P η η' v (firstTrace P (cutFamily P χ₀ p) (cutFamily P χ₀ p))
  second_trace : AbsoluteRow P η η' v (secondTrace P (cutFamily P χ₀ p) (cutFamily P χ₀ p))
  first_absolute : (AbsoluteRow P η η' v fun q z =>
      ∑ i, firstRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p) q z i) ∧
    ∀ i, AbsoluteRow P η η' v fun q z =>
      firstRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p) q z i
  second_absolute : (AbsoluteRow P η η' v fun q z =>
      ∑ i, secondRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p) q z i) ∧
    ∀ i, AbsoluteRow P η η' v fun q z =>
      secondRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p) q z i
  /-- The cap field `V_ν` converges absolutely at every point and is a Borel function in `L²`. -/
  field : (∀ q ∈ side (Icc 0 S) Space, IntegrableOn (capIntegrand (rayPhase P)
      (rayAmplitude P (traceAmplitude P χ₀ p)) (angularMul η v) q) (annulus Λ)) ∧
    Measurable ((side (Icc 0 S) Space).restrict (nullField P Λ (traceAmplitude P χ₀ p) η v)) ∧
    MemLp (nullField P Λ (traceAmplitude P χ₀ p) η v) 2 (slabVolume D)
  /-- `I[aa'FG] = ∫ V_ν conj V_ν' dμ₄`, also at every point before the integration. -/
  input_section : ∀ q, pairSection P η η' v
      (inputRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p)) q =
    nullField P Λ (traceAmplitude P χ₀ p) η v q *
      conj (nullField P Λ (traceAmplitude P χ₀ p) η' v q)
  input_pairing : Integrable (fun q => nullField P Λ (traceAmplitude P χ₀ p) η v q *
      conj (nullField P Λ (traceAmplitude P χ₀ p) η' v q)) (slabVolume D) ∧
    pairing P η η' v (slabVolume D) (inputRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p)) =
      ∫ q, nullField P Λ (traceAmplitude P χ₀ p) η v q *
        conj (nullField P Λ (traceAmplitude P χ₀ p) η' v q) ∂slabVolume D
  /-- A change of `h₀` on a null set preserves the cap field and all section integrals, with the
  zero convention. -/
  change : ∀ v' : Space → ℂ, v =ᵐ[MeasureTheory.volume] v' →
    (∀ q, nullField P Λ (traceAmplitude P χ₀ p) η v q =
      nullField P Λ (traceAmplitude P χ₀ p) η v' q) ∧
    ∀ B q, pairSection P η η' v B q = pairSection P η η' v' B q ∧
      ∫⁻ z, ‖pairDensity P η η' v B q z‖ₑ = ∫⁻ z, ‖pairDensity P η η' v' B q z‖ₑ ∧
      (Integrable (pairDensity P η η' v B q) ↔ Integrable (pairDensity P η η' v' B q))

variable {P : SpherePhase D} {Λ c r K : ℝ} {ν ν' : Sphere} {η η' : Sphere → ℝ} {v : Space → ℂ}

namespace OrderedCaps

variable (h : OrderedCaps P Λ c r K ν ν' η η' v)
include h

/-- The hypotheses are symmetric in the two caps. -/
theorem swap : OrderedCaps P Λ c r K ν' ν η' η v where
  one_le := h.one_le
  pos := h.pos
  aperture := h.aperture
  one_le_K := h.one_le_K
  separated := h.separated.trans_eq (congrArg _ (norm_sub_rev _ _))
  chord q hq α hα β hβ := h.chord q hq α (union_comm _ _ ▸ hα) β (union_comm _ _ ▸ hβ)
  weights := h.weights.swap

theorem gap_pos : 0 < (r - 2 * c) ^ 2 / (2 * K ^ 2 * Λ) := by
  have h₁ := sub_pos.mpr h.aperture
  have h₂ := zero_lt_one.trans_le h.one_le_K
  have h₃ := zero_lt_one.trans_le h.one_le
  positivity

/-- `-q ≥ (r_* - 2c_*)²/(2K²Λ) > 0` at every point of the closed slab and on `𝒫`. -/
theorem gap {q : Event} (hq : q ∈ side (Icc 0 S) Space) {z : Space × Space}
    (hz : z ∈ capPairs Λ (c / √Λ) ν ν') :
    (r - 2 * c) ^ 2 / (2 * K ^ 2 * Λ) ≤ -Canonical.q P q (unit z.1) (unit z.2) := by
  have hΛ := zero_lt_one.trans_le h.one_le
  have h₁ : 2 * √Λ * (c / √Λ) = 2 * c := by
    rw [mul_assoc,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hΛ).ne']
  have h₂ := (Canonical.angle_scalars P (p := q) hq.1 (mem_univ (unit z.1))
    (mem_univ (unit z.2))).1
  have h₃ := (separation_scalar (s := Canonical.s P q (unit z.1) (unit z.2)) hΛ
    (zero_lt_one.trans_le h.one_le_K) (h₁.trans_lt h.aperture) h.separated
      (cap_distance hz.1.2 hz.2.2) (h.chord q hq _ (.inl hz.1.2) _ (.inr hz.2.2)) (by
        rw [Canonical.q] at h₂
        linarith)).1
  rw [h₁] at h₃
  exact h₃.trans_eq (neg_sub _ _).symm

end OrderedCaps

/-- A function that is Borel on the closed slab is Borel on every slice. -/
theorem slice_borel {W : Type*} [MeasurableSpace W] {F : Event → W}
    (hF : Measurable ((side (Icc 0 S) Space).restrict F)) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Measurable fun x => F (t,x) := by
  have h : Measurable fun x : Space => (⟨(t,x),ht,mem_univ x⟩ : side (Icc 0 S) Space) :=
    measurable_prodMk_left.subtype_mk
  exact hF.comp h

/-- The conclusions for the given order. -/
theorem OrderedCaps.adjoints (h : OrderedCaps P Λ c r K ν ν' η η' v) {K₀ : Set Space}
    (hK : IsCompact K₀) {χ₀ : Event → ℝ} (hχ : ContDiffOn ℝ ∞ χ₀ (side (Icc 0 S) Space))
    (hs : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → χ₀ q = 0) (p : ℕ) :
    NullAdjoints P χ₀ p Λ c r K ν ν' η η' v := by
  have w := h.weights
  have hf := traceAmplitude_joint P p hχ
  have h₀ : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → ∀ θ, traceAmplitude P χ₀ p q θ = 0 :=
    fun q hq hq' θ => by rw [traceAmplitude,hs q hq hq',zero_mul,zero_mul]
  have hF : P.JointFunction (cutFamily P χ₀ p) := joint_complex hf
  have hF₀ : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → ∀ θ, cutFamily P χ₀ p q θ = 0 :=
    fun q hq hq' θ => by rw [cutFamily,h₀ q hq hq',Complex.ofReal_zero]
  have hq : ∀ q ∈ side (Icc 0 S) Space, ∀ z ∈ capPairs Λ (c / √Λ) ν ν',
      Canonical.q P q (unit z.1) (unit z.2) ≠ 0 :=
    fun q hq z hz => (neg_pos.mp (h.gap_pos.trans_le (h.gap hq hz))).ne
  obtain ⟨r₁,r₂,r₃,r₄,r₅⟩ := row_symbols hF hF hK.isClosed hF₀ (fun _ hz => w.nonzero hz) hq
  have s₄ := PairSymbol.pairing_sum (P := P) r₄ w hK
  have s₅ := PairSymbol.pairing_sum (P := P) r₅ w hK
  have i₁ := first_identity w hK hF hF hF₀ hq
  have i₂ := second_identity w hK hF hF hF₀ hq
  rw [← s₄] at i₁
  rw [← s₅] at i₂
  obtain ⟨f₁,f₂,-⟩ := nullField_spec w hK hf h₀
  exact
    { gap_pos := h.gap_pos
      gap := fun q hq z hz => h.gap hq hz
      borel := fun B hB => ⟨(section_borel w hB).1,
        fun t ht => slice_borel (section_borel w hB).1 ht,(section_borel w hB).2.2⟩
      caps := fun B q => (section_caps w q).1
      first := i₁
      first_sum := s₄
      second := i₂
      second_sum := s₅
      input_absolute := r₁.absolute w hK
      first_trace := r₂.absolute w hK
      second_trace := r₃.absolute w hK
      first_absolute := ⟨(PairSymbol.sum r₄).absolute w hK,fun i => (r₄ i).absolute w hK⟩
      second_absolute := ⟨(PairSymbol.sum r₅).absolute w hK,fun i => (r₅ i).absolute w hK⟩
      field := ⟨f₁,f₂,(nullField_square w hK hf h₀).1⟩
      input_section := input_section w _
      input_pairing := input_pairing w hK hf h₀
      change := fun v' hv => ⟨fun q => (nullField_change P Λ _ η hv q).1,
        fun B q => section_change hv B q⟩ }

/-- **Lemma** `st:p1-adjoint:identity`. The two null adjoints on the ordered physical product, in
both orders of the caps. -/
theorem null_adjoints (h : OrderedCaps P Λ c r K ν ν' η η' v) {K₀ : Set Space}
    (hK : IsCompact K₀) {χ₀ : Event → ℝ} (hχ : ContDiffOn ℝ ∞ χ₀ (side (Icc 0 S) Space))
    (hs : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → χ₀ q = 0) (p : ℕ) :
    NullAdjoints P χ₀ p Λ c r K ν ν' η η' v ∧ NullAdjoints P χ₀ p Λ c r K ν' ν η' η v :=
  ⟨h.adjoints hK hχ hs p,h.swap.adjoints hK hχ hs p⟩

end Curvature.Aggregation.OrientedGram
