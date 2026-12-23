import Curvature.Aggregation.CompactSpatial.Symbols
import Curvature.Aggregation.OrientedGram.CompactRemainder

/-!
# One spatial current for the slab and the time faces

Lemma `st:fd140-2:compact-adjoint`. In the sum of the two orders of `A_tr = I[c₊𝒮]` and of
`B_t = I_t[c₊ff']` the reverse integral is conjugated and its frequencies are exchanged. The scalars
`𝒮 = Yf'+fY'` and `ff'` are real and symmetric, so the sum has the multiplier
`i(λa-λ'a')R/(λλ'q)`, which times `e^{iΦ}` is `(R/h)W(e^{iΦ})/(λλ')` for `W = N+N'`. The weighted
spatial adjoint for each pair of frequencies and Fubini's theorem give
`𝔖A_tr = -Re I[Div₄(𝒮W/h)/(λλ')]` and `𝔖B_t = -Re I_t[div_{g_t}(ff'W/h)/(λλ')]`. There is no
derivative in time, so the second identity holds on every slice, in particular for `t = 0` and
`t = S`.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (pairDensity pairWeight pairing)
open GeometricRows (PairField rowSymbol)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (domain phaseFactor sumN sinSq)
open Optical.NormalData (Event)
open Optical.PhaseSlab (sliceVolume slabVolume)
open OrientedGram (CapWeights PairSymbol capPairs density_weight oscillation)
open PreparedPair
open Slab (side)

namespace CompactSpatial

/-! ### Two separated caps -/

section Pairing

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    (P : SpherePhase D) {Λ δ : ℝ} {ν ν' : Sphere} {η η' : Sphere → ℝ} {v : Space → ℂ}
    {K₀ : Set Space} {R : Event → Sphere → Sphere → ℝ} (w : CapWeights Λ δ ν ν' η η' v)
    (hK : IsCompact K₀) (hR : PairField (Time.Domain.closedInterval hS) R)
    (h₀ : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → ∀ θ θ', R q θ θ' = 0)
    (hd : ∀ q ∈ side (Icc 0 S) Space, ∀ z ∈ capPairs Λ δ ν ν',
      q ∈ domain P (unit z.1) (unit z.2))
include w hK hR h₀ hd

/-- The spatial adjoint for a fixed pair of frequencies, on the slab and on every slice. -/
theorem fixed_current {z : Space × Space} (hz : z ∈ capPairs Λ δ ν ν') :
    ∫ q, oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ * sumSymbol P R q z ∂slabVolume D =
      -∫ q, oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
        rowSymbol (bulkDivergence P R) q z ∂slabVolume D ∧
    ∀ t ∈ Icc 0 S, ∫ x, oscillation P (t,x) (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
        sumSymbol P R (t,x) z ∂sliceVolume D t =
      -∫ x, oscillation P (t,x) (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
        rowSymbol (faceDivergence P R) (t,x) z ∂sliceVolume D t := by
  have hQ (z) (hz : z ∈ capPairs Λ δ ν ν') := w.nonzero hz
  have b₁ : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν') (sumSymbol P R) :=
    sumSymbol_pair P hR h₀ hQ hd
  have b₂ : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν')
      (rowSymbol (bulkDivergence P R)) := (divergence_pair P hR hK.isClosed h₀ hQ hd).1
  let k : ℂ := ((‖z.1‖ * ‖z.2‖ : ℝ) : ℂ)
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (norm_ne_zero_iff.mpr (hQ z hz).1) (norm_ne_zero_iff.mpr (hQ z hz).2))
  have e₁ (q : Event) : oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ * sumSymbol P R q z =
      k⁻¹ * (phaseFactor P (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ q *
        sumCoefficient P (fun p => R p (unit z.1) (unit z.2)) (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖
          q) := by
    rw [sumSymbol,div_eq_mul_inv]
    change phaseFactor P (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ q * (_ * k⁻¹) = _
    ring
  have e₂ (B : Event → Sphere → Sphere → ℝ) (q : Event) :
      oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ * rowSymbol B q z =
        k⁻¹ * (phaseFactor P (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ q *
          (B q (unit z.1) (unit z.2) : ℂ)) := by
    rw [rowSymbol,Complex.ofReal_div,div_eq_mul_inv]
    change phaseFactor P (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ q * (_ * k⁻¹) = _
    ring
  have hc (t : ℝ) (ht : t ∈ Icc 0 S) :
      HasCompactSupport fun x : Space => R (t,x) (unit z.1) (unit z.2) :=
    HasCompactSupport.intro hK fun x hx => h₀ (t,x) ⟨ht,mem_univ _⟩ hx _ _
  have hr : SmoothFunction (Time.Domain.closedInterval hS) Space
      fun q => R q (unit z.1) (unit z.2) := Buffer.function_of_contDiff (hR.smooth _ _)
  constructor
  · have i₁ := ((b₁.fixed_integrable (P := P) hK hz).1.const_mul k).congr
      (.of_forall fun q => (congrArg (k * ·) (e₁ q)).trans (mul_inv_cancel_left₀ hk _))
    have i₂ := ((b₂.fixed_integrable (P := P) hK hz).1.const_mul k).congr
      (.of_forall fun q => (congrArg (k * ·) (e₂ (bulkDivergence P R) q)).trans
        (mul_inv_cancel_left₀ hk _))
    simp only [e₁,e₂]
    rw [integral_const_mul,integral_const_mul,← mul_neg]
    exact congrArg (k⁻¹ * ·) (slab_adjoint P (mem_univ _) (mem_univ _) ‖z.1‖ ‖z.2‖
      (fun q hq => hd q hq z hz) hr hc i₁ i₂)
  · intro t ht
    simp only [e₁,e₂]
    rw [integral_const_mul,integral_const_mul,← mul_neg]
    exact congrArg (k⁻¹ * ·) (slice_adjoint P (mem_univ _) (mem_univ _) ‖z.1‖ ‖z.2‖ ht
      (fun x => hd (t,x) ⟨ht,mem_univ _⟩ z hz) hr (hc t ht))

/-- The identities of the pairings on the slab and on every slice. -/
theorem pairing_current : pairing P η η' v (slabVolume D) (sumSymbol P R) =
      -pairing P η η' v (slabVolume D) (rowSymbol (bulkDivergence P R)) ∧
    ∀ t ∈ Icc 0 S, pairing P η η' v ((sliceVolume D t).map (Prod.mk t)) (sumSymbol P R) =
      -pairing P η η' v ((sliceVolume D t).map (Prod.mk t)) (rowSymbol (faceDivergence P R)) := by
  have hQ (z) (hz : z ∈ capPairs Λ δ ν ν') := w.nonzero hz
  have b₁ : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν') (sumSymbol P R) :=
    sumSymbol_pair P hR h₀ hQ hd
  obtain ⟨b₂,b₃⟩ := divergence_pair P hR hK.isClosed h₀ hQ hd
  have f₁ := b₁.frequencies (P := P) w hK
  have f₂ := b₂.frequencies (P := P) w hK
  have f₃ := b₃.frequencies (P := P) w hK
  refine ⟨?_,fun t ht => ?_⟩
  · rw [f₁.1.2,f₂.1.2,← integral_neg]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ capPairs Λ δ ν ν'
    · simp only [density_weight]
      rw [integral_const_mul,integral_const_mul,(fixed_current P w hK hR h₀ hd hz).1,mul_neg]
    · simp only [pairDensity,w.weight.2.2 z hz,zero_mul,mul_zero,integral_zero,neg_zero]
  · rw [(f₁.2 t ht).2,(f₃.2 t ht).2,← integral_neg]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ capPairs Λ δ ν ν'
    · simp only [density_weight]
      rw [integral_const_mul,integral_const_mul,(fixed_current P w hK hR h₀ hd hz).2 t ht,mul_neg]
    · simp only [pairDensity,w.weight.2.2 z hz,zero_mul,mul_zero,integral_zero,neg_zero]

end Pairing

end CompactSpatial

open CompactSpatial

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace PairDatum

variable (d : PairDatum C κ)

/-! ### The two orders of a prepared pair -/

section Symmetric

variable {R : Event → Sphere → Sphere → ℝ} (hs : ∀ q θ θ', R q θ' θ = R q θ θ')
    (hR : PairField d.X.time R)
    (h₀ : ∀ q ∈ side (Icc 0 d.S) Space, q.2 ∉ tsupport C.χ₀ → ∀ θ θ', R q θ θ' = 0)
include hR h₀

/-- The symbols of the current are absolutely convergent rows. -/
theorem current_rows : d.ConvergentRow (sumSymbol d.phase R) ∧
    d.ConvergentRow (rowSymbol (bulkDivergence d.phase R)) ∧
    d.ConvergentRow (rowSymbol (faceDivergence d.phase R)) := by
  have w := d.cap_weights
  have hK : IsCompact (tsupport C.χ₀) := C.compact
  have hQ (z) (hz : z ∈ capPairs d.Λ (C.caps.c / √d.Λ) (d.pair.ν 0) (d.pair.ν 1)) := w.nonzero hz
  have hd : ∀ q ∈ side (Icc 0 d.S) Space,
      ∀ z ∈ capPairs d.Λ (C.caps.c / √d.Λ) (d.pair.ν 0) (d.pair.ν 1),
        q ∈ domain d.phase (unit z.1) (unit z.2) :=
    fun q hq z hz => (d.row_domain hq.1 (d.caps_eq ▸ hz)).1
  obtain ⟨b₂,b₃⟩ := divergence_pair d.phase hR hK.isClosed h₀ hQ hd
  exact ⟨((sumSymbol_pair d.phase hR h₀ hQ hd).absolute w hK).convergent,
    (b₂.absolute w hK).convergent,(b₃.absolute w hK).convergent⟩

/-- The identities of the ordered integrals of the current. -/
theorem current_identity : d.I (sumSymbol d.phase R) =
      -d.I (rowSymbol (bulkDivergence d.phase R)) ∧
    ∀ t ∈ Icc 0 d.S, d.It t (sumSymbol d.phase R) =
      -d.It t (rowSymbol (faceDivergence d.phase R)) :=
  pairing_current d.phase d.cap_weights C.compact hR h₀
    fun _ hq _ hz => (d.row_domain hq.1 (d.caps_eq ▸ hz)).1

include hs

/-- The real parts of the two orders of `c₊R` add up to minus the real part of the pairing of the
divergence. -/
theorem symmetric_current (h : d.ConvergentRow (orderedSymbol d.phase R)) :
    (d.I (orderedSymbol d.phase R)).re + (d.swap.I (orderedSymbol d.phase R)).re =
      -(d.I (rowSymbol (bulkDivergence d.phase R))).re ∧
    ∀ t ∈ Icc 0 d.S, (d.It t (orderedSymbol d.phase R)).re +
        (d.swap.It t (orderedSymbol d.phase R)).re =
      -(d.It t (rowSymbol (faceDivergence d.phase R))).re := by
  have w := d.cap_weights
  obtain ⟨a₁,-,-⟩ := d.current_rows hR h₀
  obtain ⟨i₁,i₂⟩ := d.current_identity hR h₀
  have e (q : Event) (hq : q.1 ∈ Icc 0 d.S) (z : Space × Space) (hz : z ∈ d.caps) :
      orderedSymbol d.phase R q z + conj (orderedSymbol d.phase R q z.swap) =
        sumSymbol d.phase R q z :=
    ordered_sum d.phase (Q := d.caps) (fun z hz => w.nonzero (d.caps_eq ▸ hz))
      (fun q hq z hz => (d.row_domain hq.1 hz).1) hs ⟨hq,mem_univ _⟩ hz
  have key (μ : Measure Event) [SFinite μ] (hμ : ∀ᵐ q ∂μ, q.1 ∈ Icc 0 d.S)
      (h₁ : d.Admissible μ (sumSymbol d.phase R))
      (h₂ : d.Admissible μ (orderedSymbol d.phase R)) :
      d.pair.pairing μ (sumSymbol d.phase R) = d.pair.pairing μ (orderedSymbol d.phase R) +
        d.pair.pairing μ fun q z => conj (orderedSymbol d.phase R q z.swap) := by
    have h₃ : d.Admissible μ fun q z => conj (orderedSymbol d.phase R q z.swap) :=
      (h₁.add (h₂.smul (-1))).congr hμ fun q hq z hz => by
        rw [← e q hq z hz]
        ring
    rw [← pairing_add h₂ h₃]
    exact CapInputs.pairing_congr (hμ.mono fun q hq z hz =>
      (e q hq z (by_contra fun h' => hz (d.weight_off h'))).symm)
  constructor
  · haveI := d.physical.1.1
    have h₁ := key d.X.dV d.physical.1.2 a₁.bulk h.bulk
    have h₂ : (d.swap.I (orderedSymbol d.phase R)).re =
        (d.I fun q z => conj (orderedSymbol d.phase R q z.swap)).re := by
      rw [I_swap,Complex.conj_re]
    rw [h₂,← Complex.add_re,← Complex.neg_re,← i₁]
    exact congrArg Complex.re h₁.symm
  · intro t ht
    haveI := (d.physical.2 t ht).1
    have h₁ := key (PairChoice.timeFace d.X t) (d.physical.2 t ht).2
      (It_eq.1.mpr (a₁.slice t ht)) (It_eq.1.mpr (h.slice t ht))
    have h₂ : (d.swap.It t (orderedSymbol d.phase R)).re =
        (d.It t fun q z => conj (orderedSymbol d.phase R q z.swap)).re := by
      rw [It_swap,Complex.conj_re]
    rw [h₂,← Complex.add_re,← Complex.neg_re,← i₂ t ht]
    exact congrArg Complex.re h₁.symm

end Symmetric

/-- **Lemma** `st:fd140-2:compact-adjoint`. For a prepared pair the ordered integrals `A_tr` and
`B_t = B_t(f,f')` in both orders and the integrals on the right converge absolutely, and
`𝔖A_tr = -Re I[Div₄(𝒮W/h)/(λλ')]`, `𝔖B_t = -Re I_t[div_{g_t}(ff'W/h)/(λλ')]` with `W = N+N'`. The
second identity holds for every `t ∈ [0,S]`, in particular for `t = 0` and `t = S`. -/
theorem spatial_current :
    (d.ConvergentRow (transportSymbol d.phase d.f d.f) ∧
      d.swap.ConvergentRow (transportSymbol d.swap.phase d.swap.f d.swap.f) ∧
      d.ConvergentRow (traceSymbol d.phase d.f d.f) ∧
      d.swap.ConvergentRow (traceSymbol d.swap.phase d.swap.f d.swap.f)) ∧
    (d.ConvergentRow (rowSymbol (transportDivergence d.phase d.f d.f)) ∧
      d.ConvergentRow (rowSymbol (traceDivergence d.phase d.f d.f))) ∧
    d.sym (fun d => d.Atr) = -(d.I (rowSymbol (transportDivergence d.phase d.f d.f))).re ∧
    ∀ t ∈ Icc 0 d.S, d.sym (fun d => d.Bt d.f d.f t) =
      -(d.It t (rowSymbol (traceDivergence d.phase d.f d.f))).re := by
  obtain ⟨-,t₁,t₂,-,-⟩ := d.remainder_rows
  obtain ⟨-,s₁,s₂,-,-⟩ := d.swap.remainder_rows
  obtain ⟨hf,-,-,hz⟩ := d.row_scalars
  have r₁ : PairField d.X.time (slopeSum d.phase d.f d.f) := field_slopeSum hf hf
  have r₂ : PairField d.X.time fun q θ θ' => d.f q θ * d.f q θ' := field_product hf hf
  have z₁ : ∀ q ∈ side (Icc 0 d.S) Space, q.2 ∉ tsupport C.χ₀ → ∀ θ θ',
      slopeSum d.phase d.f d.f q θ θ' = 0 := fun q hq hq' θ θ' => by
    rw [slopeSum,(hz q hq.1 hq' θ).2.2,(hz q hq.1 hq' θ).1,zero_mul,zero_mul,add_zero]
  have z₂ : ∀ q ∈ side (Icc 0 d.S) Space, q.2 ∉ tsupport C.χ₀ → ∀ θ θ',
      d.f q θ * d.f q θ' = 0 := fun q hq hq' θ θ' => by rw [(hz q hq.1 hq' θ).1,zero_mul]
  refine ⟨⟨t₁,s₁,t₂,s₂⟩,⟨(d.current_rows r₁ z₁).2.1,(d.current_rows r₂ z₂).2.2⟩,?_,?_⟩
  · exact (d.symmetric_current (fun q θ θ' => by rw [slopeSum,slopeSum]; ring) r₁ z₁ t₁).1
  · exact (d.symmetric_current (fun q θ θ' => mul_comm _ _) r₂ z₂ t₂).2

end PairDatum
end Curvature.Aggregation
