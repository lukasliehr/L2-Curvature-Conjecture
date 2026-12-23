import Curvature.Aggregation.GeometricRows.Symbols

/-!
# The compact spatial adjoint for two caps

For Lemma `st:fd144-1:compact-adjoint` with general Borel weights on two separated annular caps.
The symbol `B = iaFff'/λ'`, the symbol `𝕮` and each of its rows are absolutely integrable against
the Gram weights, on the slab and on every slice, and `𝒢[B] = 𝒢[𝕮]`. The pairing of `𝕮` is the
sum of the pairings of the rows. A bounded product on the compact cylinder has integrable length
against the absolute Gram weights.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal Manifold NNReal Topology
noncomputable section

namespace Curvature.Aggregation.GeometricRows

open Angular (Space Sphere)
open CapInputs (compact_volumes pairDensity pairWeight pairing pairing_congr pairing_add
  pairDensity_norm)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (RegularOn RelOpen amplitude domain phaseFactor phaseOperator
  regular_of_smooth relOpen_space slab_adjoint)
open Optical.NormalData (Event)
open Optical.PhaseSlab (sliceVolume slabVolume)
open OrientedGram (AbsoluteRow CapWeights PairSymbol capPairs compact_integrable oscillation
  pairing_identity slabVolume_mem)
open Slab (side)

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    {P : SpherePhase D} {f g : Event → Sphere → ℝ} {Λ δ : ℝ} {ν ν' : Sphere}
    {η η' : Sphere → ℝ} {v : Space → ℂ} {K₀ : Set Space}

/-- The amplitude of the input is `C¹` where `h > 0`. -/
theorem amplitude_regular {J : Time.Domain} {D : NormalSlab J Space Space} {P : SpherePhase D}
    {f g : Event → Sphere → ℝ} (hf : P.JointFunction f) (hg : P.JointFunction g)
    {θ θ' : Sphere} (l : ℝ) {Ω : Set Event} (hs : Ω ⊆ domain P θ θ') :
    RegularOn Space J 1 (fun r => amplitude P r θ θ' l (fun p => f p θ) fun p => g p θ') Ω := by
  have h₁ : RegularOn Space J 1 (fun r => (P.b r θ)⁻¹) Ω :=
    (regular_of_smooth (Canonical.smooth_b P (mem_univ θ)) 1 Ω).inv fun r hr =>
      (P.b_pos (hs hr).1.1 (mem_univ _)).ne'
  have h₂ : RegularOn Space J 1 (fun r => Canonical.F P r θ θ') Ω :=
    Canonical.regular_F (m := 1) P (mem_univ θ) (mem_univ θ') hs
  have h₃ : RegularOn Space J 1 (fun p => f p θ) Ω :=
    regular_of_smooth (PhaseSlab.joint_slab hf (mem_univ θ)) 1 Ω
  have h₄ : RegularOn Space J 1 (fun p => g p θ') Ω :=
    regular_of_smooth (PhaseSlab.joint_slab hg (mem_univ θ')) 1 Ω
  let L : ℝ →L[ℝ] ℂ := ContinuousLinearMap.toSpanSingleton ℝ (Complex.I / (l : ℂ))
  refine (((h₁.smul h₂).smul (h₃.smul h₄)).comp_linear L).congr fun r _ => ?_
  rw [ContinuousLinearMap.toSpanSingleton_apply]
  simp only [amplitude,Canonical.a,smul_eq_mul,Complex.real_smul]
  push_cast
  ring

/-- The conclusions of the lemma for two caps. The symbols `B = iaFff'/λ'` and `𝕮`, the products of
`F` or of one of its parts with the derivatives of the scalars, the rows with a derivative of a
coefficient and the quadratic rows are absolutely integrable against the Gram weights on the slab
and on every slice, `𝒢[B] = 𝒢[𝕮]`, and `𝒢[𝕮]` is the sum over the rows. -/
structure CompactAdjoint (P : SpherePhase D) (η η' : Sphere → ℝ) (v : Space → ℂ)
    (f g : Event → Sphere → ℝ) : Prop where
  input : AbsoluteRow P η η' v (inputSymbol P f g)
  coefficient : AbsoluteRow P η η' v (coefficientSymbol P f g)
  leading : ∀ j, AbsoluteRow P η η' v (leadingSymbol P f g j)
  scalar : ∀ i j, AbsoluteRow P η η' v (scalarSymbol P f g i j)
  slope : ∀ i, AbsoluteRow P η η' v (slopeSymbol P f g i)
  quadratic : ∀ i, AbsoluteRow P η η' v (quadraticSymbol P f g i)
  adjoint : pairing P η η' v (slabVolume D) (inputSymbol P f g) =
    pairing P η η' v (slabVolume D) (coefficientSymbol P f g)
  rows : pairing P η η' v (slabVolume D) (coefficientSymbol P f g) =
    (∑ i, ∑ j, pairing P η η' v (slabVolume D) (scalarSymbol P f g i j)) +
      ∑ i, pairing P η η' v (slabVolume D) (slopeSymbol P f g i) +
        ∑ i, pairing P η η' v (slabVolume D) (quadraticSymbol P f g i)

section Fixed

variable {Q : Set (Space × Space)} {B : Event → Space × Space → ℂ}
    (hB : PairSymbol (Time.Domain.closedInterval hS) K₀ Q B) (hK : IsCompact K₀)
    {z : Space × Space} (hz : z ∈ Q)
include hB hK hz

/-- A pair symbol at a fixed pair of frequencies is integrable on the slab. -/
theorem symbol_slab : Integrable (fun q => B q z) (slabVolume D) :=
  (compact_integrable (D := D) (F := fun q => B q z)
    (hB.continuous.comp (Continuous.prodMk_left z).continuousOn fun _ hq => ⟨hq,hz⟩) hK
      fun q hq hq' => hB.off q hq hq' z hz).1

omit hK hB hz in
/-- The slab is everything for the spacetime volume. -/
theorem slab_indicator {F : Event → ℂ} :
    (PhaseSlab.space (Time.Domain.closedInterval hS) Space).indicator F =ᵐ[slabVolume D] F :=
  (slabVolume_mem D).mono fun q hq =>
    indicator_of_mem (show q ∈ PhaseSlab.space (Time.Domain.closedInterval hS) Space from
      ⟨hq,mem_univ _⟩) F

/-- On every slice a pair symbol has compact support. -/
theorem symbol_support {t : ℝ} (ht : t ∈ Icc 0 S) : HasCompactSupport
    fun x : {x : Space // (t,x) ∈ PhaseSlab.space (Time.Domain.closedInterval hS) Space} =>
      B (t,x) z := by
  have hc : IsCompact ((↑) ⁻¹' K₀ :
      Set {x : Space // (t,x) ∈ PhaseSlab.space (Time.Domain.closedInterval hS) Space}) := by
    refine Topology.IsInducing.subtypeVal.isCompact_preimage' hK ?_
    exact fun x _ => ⟨⟨x,ht,mem_univ x⟩,rfl⟩
  exact HasCompactSupport.intro hc fun x hx => hB.off (t,x) ⟨ht,mem_univ _⟩ hx z hz

end Fixed

/-- The weighted symbol without the phase is integrable for the product measure. -/
theorem weighted_integrable (P : SpherePhase D) (w : CapWeights Λ δ ν ν' η η' v)
    (hK : IsCompact K₀)
    {B : Event → Space × Space → ℂ}
    (hB : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν') B) :
    Integrable (fun p : Event × (Space × Space) => pairWeight η η' v p.2 * B p.1 p.2)
      ((slabVolume D).prod volume) := by
  have h := (hB.absolute (P := P) w hK).bulk
  have hp := CapInputs.phase_factor_measurable (P := P) (slabVolume_mem D)
  have e (p : Event × (Space × Space)) : pairWeight η η' v p.2 * B p.1 p.2 =
      conj (Complex.exp (Complex.I * ↑(Canonical.Φ P p.1 (unit p.2.1) (unit p.2.2)
        ‖p.2.1‖ ‖p.2.2‖))) * pairDensity P η η' v B p.1 p.2 := by
    rw [pairDensity,← mul_assoc,Complex.conj_mul',mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  exact h.mono (((Complex.continuous_conj.comp_aestronglyMeasurable hp).mul h.1).congr
    (.of_forall fun p => (e p).symm)) (.of_forall fun p => (pairDensity_norm p.1 p.2).ge)

/-- The spatial adjoint at a fixed pair of angles for a `C¹` function on the whole slab. -/
theorem slab_pair {H : Event → ℂ} {θ θ' : Sphere} {l : ℝ} (l' : ℝ) (hl : l ≠ 0)
    (hs : PhaseSlab.space (Time.Domain.closedInterval hS) Space ⊆ domain P θ θ')
    (hH : RegularOn Space (Time.Domain.closedInterval hS) 1 H
      (PhaseSlab.space (Time.Domain.closedInterval hS) Space))
    (hc : ∀ t ∈ Icc 0 S, HasCompactSupport
      fun x : {x : Space // (t,x) ∈ PhaseSlab.space (Time.Domain.closedInterval hS) Space} =>
        H (t,x))
    (h₁ : Integrable H (slabVolume D)) (h₂ : Integrable (phaseOperator P θ θ' l H) (slabVolume D)) :
    ∫ q, oscillation P q θ θ' l l' * H q ∂slabVolume D =
      ∫ q, oscillation P q θ θ' l l' * phaseOperator P θ θ' l H q ∂slabVolume D := by
  have h := slab_adjoint P (θ := θ) (θ' := θ') (mem_univ _) (mem_univ _) l' hl
    (relOpen_space (J := Time.Domain.closedInterval hS) (M := Space)) hs hH hc
    (h₁.congr slab_indicator.symm) (h₂.congr slab_indicator.symm)
  refine (integral_congr_ae ?_).trans (h.trans (integral_congr_ae ?_))
  · exact slab_indicator.symm.mono fun q hq => congrArg (oscillation P q θ θ' l l' * ·) hq
  · exact slab_indicator.mono fun q hq => congrArg (oscillation P q θ θ' l l' * ·) hq

section Identity

variable (w : CapWeights Λ δ ν ν' η η' v) (hK : IsCompact K₀) (hf : P.JointFunction f)
    (hg : P.JointFunction g)
    (h₀ : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → ∀ θ, f q θ = 0)
    (hd : ∀ q ∈ side (Icc 0 S) Space, ∀ z ∈ capPairs Λ δ ν ν',
      q ∈ domain P (unit z.1) (unit z.2))
include w hK hf hg h₀ hd

/-- The spatial adjoint at a fixed pair of frequencies, integrated over the slab. -/
theorem fixed_adjoint {z : Space × Space} (hz : z ∈ capPairs Λ δ ν ν') :
    ∫ q, oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ * inputSymbol P f g q z ∂slabVolume D =
      ∫ q, oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
        coefficientSymbol P f g q z ∂slabVolume D := by
  have hQ (z) (hz : z ∈ capPairs Λ δ ν ν') := w.nonzero hz
  have b₁ : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν')
      (inputSymbol P f g) := inputSymbol_pair hQ hd hf hg h₀
  have b₂ : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν')
      (coefficientSymbol P f g) := coefficientSymbol_pair hQ hd hf hg hK.isClosed h₀
  exact slab_pair ‖z.2‖ (norm_ne_zero_iff.mpr (hQ z hz).1) (fun q hq => hd q hq z hz)
    (amplitude_regular hf hg ‖z.2‖ fun q hq => hd q hq z hz)
    (fun t ht => symbol_support b₁ hK hz ht) (symbol_slab b₁ hK hz) (symbol_slab b₂ hK hz)

/-- `𝒢[B] = 𝒢[𝕮]`. -/
theorem pairing_adjoint : pairing P η η' v (slabVolume D) (inputSymbol P f g) =
    pairing P η η' v (slabVolume D) (coefficientSymbol P f g) := by
  have hQ (z) (hz : z ∈ capPairs Λ δ ν ν') := w.nonzero hz
  have b₁ : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν')
      (inputSymbol P f g) := inputSymbol_pair hQ hd hf hg h₀
  have b₂ : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν')
      (coefficientSymbol P f g) := coefficientSymbol_pair hQ hd hf hg hK.isClosed h₀
  have h₁ := (b₁.frequencies (P := P) w hK).1.2
  have h₂ := (b₂.frequencies (P := P) w hK).1.2
  refine h₁.trans ((integral_congr_ae (.of_forall fun z => ?_)).trans h₂.symm)
  by_cases hz : z ∈ capPairs Λ δ ν ν'
  · have e (B : Event → Space × Space → ℂ) (q : Event) : pairDensity P η η' v B q z =
        pairWeight η η' v z *
          (oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ * B q z) := by
      change Complex.exp _ * (_ * _) = _ * (Complex.exp _ * _)
      ring
    simp only [e]
    rw [integral_const_mul,integral_const_mul,fixed_adjoint w hK hf hg h₀ hd hz]
  · simp only [pairDensity,w.weight.2.2 z hz,zero_mul,mul_zero]

/-- The pairing of `𝕮` is the sum of the pairings of its rows. -/
theorem pairing_rows : pairing P η η' v (slabVolume D) (coefficientSymbol P f g) =
    (∑ i, ∑ j, pairing P η η' v (slabVolume D) (scalarSymbol P f g i j)) +
      ∑ i, pairing P η η' v (slabVolume D) (slopeSymbol P f g i) +
        ∑ i, pairing P η η' v (slabVolume D) (quadraticSymbol P f g i) := by
  have hQ (z) (hz : z ∈ capPairs Λ δ ν ν') := w.nonzero hz
  have s₁ (i j) : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν')
      (scalarSymbol P f g i j) := scalarSymbol_pair hQ hd hf hg hK.isClosed h₀ i j
  have s₂ (i) : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν')
      (slopeSymbol P f g i) := slopeSymbol_pair hQ hd hf hg h₀ i
  have s₃ (i) : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν')
      (quadraticSymbol P f g i) := quadraticSymbol_pair hQ hd hf hg h₀ i
  have t₁ (i) : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν')
      fun q z => ∑ j, scalarSymbol P f g i j q z := PairSymbol.sum (s₁ i)
  have i₁ {B : Event → Space × Space → ℂ}
      (hB : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν') B) :
      Integrable (fun p : Event × (Space × Space) => pairWeight η η' v p.2 * B p.1 p.2)
        ((slabVolume D).prod volume) := weighted_integrable P w hK hB
  have e₁ : pairing P η η' v (slabVolume D) (coefficientSymbol P f g) =
      pairing P η η' v (slabVolume D) fun q z =>
        ((∑ i, ∑ j, scalarSymbol P f g i j q z) + ∑ i, slopeSymbol P f g i q z) +
          ∑ i, quadraticSymbol P f g i q z :=
    pairing_congr ((slabVolume_mem D).mono fun q hq z hz => coefficientSymbol_sum hQ hd hf hg
      ⟨hq,mem_univ _⟩ (by_contra fun h => hz (w.weight.2.2 z h)))
  have h₁ := i₁ ((PairSymbol.sum t₁).add (PairSymbol.sum s₂))
  rw [e₁,pairing_add (slabVolume_mem D) h₁ (i₁ (PairSymbol.sum s₃)),
    pairing_add (slabVolume_mem D) (i₁ (PairSymbol.sum t₁)) (i₁ (PairSymbol.sum s₂)),
    PairSymbol.pairing_sum t₁ w hK,PairSymbol.pairing_sum s₂ w hK,PairSymbol.pairing_sum s₃ w hK]
  exact congrArg (· + _ + _) (Finset.sum_congr rfl fun i _ => PairSymbol.pairing_sum (s₁ i) w hK)

/-- **Lemma `st:fd144-1:compact-adjoint`** for general weights, first part. -/
theorem compact_adjoint : CompactAdjoint P η η' v f g := by
  have hQ (z) (hz : z ∈ capPairs Λ δ ν ν') := w.nonzero hz
  have hc := hK.isClosed
  have a {B : Event → Space × Space → ℂ}
      (hB : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν') B) :
      AbsoluteRow P η η' v B := hB.absolute w hK
  exact ⟨a (inputSymbol_pair hQ hd hf hg h₀),a (coefficientSymbol_pair hQ hd hf hg hc h₀),
    fun j => a (leadingSymbol_pair hQ hd hf hg hc h₀ j),
    fun i j => a (scalarSymbol_pair hQ hd hf hg hc h₀ i j),
    fun i => a (slopeSymbol_pair hQ hd hf hg h₀ i),
    fun i => a (quadraticSymbol_pair hQ hd hf hg h₀ i),
    pairing_adjoint w hK hf hg h₀ hd,pairing_rows w hK hf hg h₀ hd⟩

end Identity

/-! ### Bounded products -/

section Products

variable (w : CapWeights Λ δ ν ν' η η' v)
include w

/-- A product that is bounded on the cylinder `[0,S] × K₀` and zero off it has integrable length
against the absolute Gram weights, for every measure on the slab that is finite on the cylinder. -/
theorem bounded_product {μ : Measure Event} [SFinite μ] (hμ : ∀ᵐ q ∂μ, q.1 ∈ Icc 0 S)
    (hK : MeasurableSet K₀) {C : ℝ≥0} {M : Event → Space × Space → ℝ≥0∞}
    (hM : ∀ q ∈ side (Icc 0 S) Space, ∀ z ∈ capPairs Λ δ ν ν',
      M q z ≤ K₀.indicator (fun _ => (C : ℝ≥0∞)) q.2) :
    ∫⁻ p : Event × (Space × Space), ‖pairWeight η η' v p.2‖ₑ * M p.1 p.2 ∂μ.prod volume ≤
      C * μ (Icc 0 S ×ˢ K₀) * ∫⁻ z, ‖pairWeight η η' v z‖ₑ := by
  have hA : MeasurableSet (Icc 0 S ×ˢ K₀ : Set Event) := measurableSet_Icc.prod hK
  have hs : ∀ᵐ p ∂μ.prod (volume : Measure (Space × Space)), p.1.1 ∈ Icc 0 S :=
    Measure.quasiMeasurePreserving_fst.ae hμ
  have h : ∀ᵐ p ∂μ.prod (volume : Measure (Space × Space)),
      ‖pairWeight η η' v p.2‖ₑ * M p.1 p.2 ≤
        (Icc 0 S ×ˢ K₀ : Set Event).indicator (fun _ => (C : ℝ≥0∞)) p.1 *
          ‖pairWeight η η' v p.2‖ₑ := hs.mono fun p hp => by
    by_cases hz : p.2 ∈ capPairs Λ δ ν ν'
    · rw [mul_comm]
      refine mul_le_mul_left ((hM p.1 ⟨hp,mem_univ _⟩ p.2 hz).trans_eq ?_) _
      by_cases hx : p.1.2 ∈ K₀
      · rw [indicator_of_mem hx,indicator_of_mem (show p.1 ∈ Icc 0 S ×ˢ K₀ from ⟨hp,hx⟩)]
      · rw [indicator_of_notMem hx,indicator_of_notMem fun h' => hx h'.2]
    · rw [w.weight.2.2 p.2 hz,enorm_zero,zero_mul,mul_zero]
  refine (lintegral_mono_ae h).trans_eq ?_
  rw [lintegral_prod_mul (measurable_const.indicator hA).aemeasurable
    w.weight.2.1.enorm.aemeasurable,lintegral_indicator hA,setLIntegral_const]

omit w in
/-- Integration over a slice of the slab. -/
theorem slice_lintegral (t : ℝ) (F : Event × (Space × Space) → ℝ≥0∞) :
    ∫⁻ p, F p ∂((sliceVolume D t).map (Prod.mk t)).prod volume =
      ∫⁻ p : Space × (Space × Space), F ((t,p.1),p.2) ∂(sliceVolume D t).prod volume := by
  haveI := (PhaseSlab.sliceVolume_properties D t).2.2
  have e : MeasurableEmbedding (Prod.mk t : Space → Event) :=
    MeasurableEmbedding.prodMk_left t MeasurableEmbedding.id
  have hp : ((sliceVolume D t).map (Prod.mk t)).prod (volume : Measure (Space × Space)) =
      ((sliceVolume D t).prod volume).map (Prod.map (Prod.mk t) id) := by
    conv_lhs => rw [← Measure.map_id (μ := (volume : Measure (Space × Space)))]
    exact Measure.map_prod_map _ _ e.measurable measurable_id
  rw [hp,(e.prodMap MeasurableEmbedding.id).lintegral_map]
  rfl

/-- The same for the spacetime volume and for the volume of each slice. -/
theorem physical_product (hK : IsCompact K₀) {C : ℝ≥0} {M : Event → Space × Space → ℝ≥0∞}
    (hM : ∀ q ∈ side (Icc 0 S) Space, ∀ z ∈ capPairs Λ δ ν ν',
      M q z ≤ K₀.indicator (fun _ => (C : ℝ≥0∞)) q.2) :
    ∫⁻ p : Event × (Space × Space), ‖pairWeight η η' v p.2‖ₑ * M p.1 p.2
        ∂(slabVolume D).prod volume < ⊤ ∧
      ∀ t ∈ Icc 0 S, ∫⁻ p : Space × (Space × Space), ‖pairWeight η η' v p.2‖ₑ * M (t,p.1) p.2
        ∂(sliceVolume D t).prod volume < ⊤ := by
  obtain ⟨m₁,m₂⟩ := compact_volumes hS D hK
  have hw : ∫⁻ z, ‖pairWeight η η' v z‖ₑ < ⊤ := w.weight.1.2
  refine ⟨(bounded_product w (slabVolume_mem D) hK.measurableSet hM).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top m₁) hw),fun t ht => ?_⟩
  haveI := (PhaseSlab.sliceVolume_properties D t).2.2
  have m₃ : (sliceVolume D t).map (Prod.mk t) (Icc 0 S ×ˢ K₀) < ⊤ := by
    rw [Measure.map_apply measurable_prodMk_left (measurableSet_Icc.prod hK.measurableSet)]
    exact (measure_mono fun x hx => hx.2).trans_lt (m₂ t)
  rw [← slice_lintegral (D := D) t fun p => ‖pairWeight η η' v p.2‖ₑ * M p.1 p.2]
  exact (bounded_product w (OrientedGram.slice_mem D ht) hK.measurableSet hM).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top m₃) hw)

omit w in
theorem density_enorm {B : Event → Space × Space → ℂ} (q : Event) (z : Space × Space) :
    ‖pairDensity P η η' v B q z‖ₑ = ‖pairWeight η η' v z‖ₑ * ‖B q z‖ₑ := by
  rw [← enorm_mul,← ofReal_norm,← ofReal_norm,pairDensity_norm]

/-- For a Borel symbol which is bounded on the cylinder and zero off it the pairing converges
absolutely on the slab and on every slice. -/
theorem borel_product (hK : IsCompact K₀) {C : ℝ≥0} {B : Event → Space × Space → ℂ}
    (hB : OrientedGram.BorelMultiplier S (capPairs Λ δ ν ν') B)
    (hM : ∀ q ∈ side (Icc 0 S) Space, ∀ z ∈ capPairs Λ δ ν ν',
      ‖B q z‖ₑ ≤ K₀.indicator (fun _ => (C : ℝ≥0∞)) q.2) :
    Integrable (fun p : Event × (Space × Space) => pairDensity P η η' v B p.1 p.2)
        ((slabVolume D).prod volume) ∧
      ∀ t ∈ Icc 0 S, Integrable (fun p : Space × (Space × Space) =>
        pairDensity P η η' v B (t,p.1) p.2) ((sliceVolume D t).prod volume) := by
  have h₁ : ∫⁻ p : Event × (Space × Space), ‖pairWeight η η' v p.2‖ₑ * ‖B p.1 p.2‖ₑ
      ∂(slabVolume D).prod volume < ⊤ :=
    (physical_product (D := D) w hK (M := fun q z => ‖B q z‖ₑ) hM).1
  have h₂ (t) (ht : t ∈ Icc 0 S) : ∫⁻ p : Space × (Space × Space),
      ‖pairWeight η η' v p.2‖ₑ * ‖B (t,p.1) p.2‖ₑ ∂(sliceVolume D t).prod volume < ⊤ :=
    (physical_product (D := D) w hK (M := fun q z => ‖B q z‖ₑ) hM).2 t ht
  obtain ⟨Ψ,hΨ,h⟩ := OrientedGram.density_borel (P := P) w hB
  have m₁ : AEStronglyMeasurable (fun p : Event × (Space × Space) =>
      pairDensity P η η' v B p.1 p.2) ((slabVolume D).prod volume) := by
    have hs : ∀ᵐ p ∂(slabVolume D).prod (volume : Measure (Space × Space)), p.1.1 ∈ Icc 0 S :=
      Measure.quasiMeasurePreserving_fst.ae (slabVolume_mem D)
    exact hΨ.aestronglyMeasurable.congr
      (hs.mono fun p hp => (h p.1 ⟨hp,mem_univ _⟩ p.2).symm)
  have m₂ (t) (ht : t ∈ Icc 0 S) : AEStronglyMeasurable (fun p : Space × (Space × Space) =>
      pairDensity P η η' v B (t,p.1) p.2) ((sliceVolume D t).prod volume) := by
    have hm : Measurable fun p : Space × (Space × Space) => Ψ ((t,p.1),p.2) :=
      hΨ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact hm.aestronglyMeasurable.congr
      (.of_forall fun p => (h (t,p.1) ⟨ht,mem_univ _⟩ p.2).symm)
  refine ⟨⟨m₁,?_⟩,fun t ht => ⟨m₂ t ht,?_⟩⟩
  · refine lt_of_eq_of_lt (lintegral_congr fun p => ?_) h₁
    exact density_enorm p.1 p.2
  · refine lt_of_eq_of_lt (lintegral_congr fun p => ?_) (h₂ t ht)
    exact density_enorm (t,p.1) p.2

/-- `‖v‖₁ ≤ |𝒜_Λ|^(1/2) ‖v‖₂ < ∞`. -/
theorem mass_bound : ∫⁻ ξ, ‖v ξ‖ₑ ≤
      volume (Spectral.annulus Λ) ^ (1/2 : ℝ) * eLpNorm v 2 volume ∧
    volume (Spectral.annulus Λ) ^ (1/2 : ℝ) * eLpNorm v 2 volume < ⊤ :=
  ⟨w.datum.mean,ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (Spectral.annulus_support w.scale).compact.measure_lt_top.ne) w.datum.square.2⟩

end Products

end Curvature.Aggregation.GeometricRows
