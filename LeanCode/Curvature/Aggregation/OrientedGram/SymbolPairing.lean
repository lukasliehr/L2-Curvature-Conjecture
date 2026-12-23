import Curvature.Aggregation.OrientedGram.RowSymbols

/-!
# Section integrals and pairings on two annular caps

For Lemma `st:p1-adjoint:identity`. On the product `𝒫 = 𝒜_ν × 𝒜_ν'` of two annular caps the weight
`w = η_ν(ω) η_ν'(ω') h₀(ξ) conj (h₀(ξ'))` is absolutely integrable. For a multiplier `B` that is
Borel on `[0,S] × ℝ³ × 𝒫` the section integral `∫_𝒫 e^{iΦ} B w` is a Borel function on the closed
slab, equal to zero where the absolute integral is infinite. For a jointly continuous multiplier
that vanishes off `[0,S] × K₀` all sections converge absolutely, and so do the integrals over the
products with the spacetime volume and with the volume of each slice. A change of `h₀` on a null set
changes no section integral.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Angular (Space Sphere)
open CapInputs (compact_volumes pairDensity pairDensity_norm pairSection pairWeight pairing)
open Initial.Differentiate (unit unit_measurable)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Optical.PhaseSlab (joint_continuousOn slabVolume sliceVolume)
open Slab (side)
open Spectral (Datum annulus annulus_support)

/-! ### The weights of an ordered pair -/

/-- The product `𝒫 = 𝒜_ν × 𝒜_ν'` of the annular caps. -/
def capPairs (Λ δ : ℝ) (ν ν' : Sphere) : Set (Space × Space) :=
  capAnnulus Λ δ ν ×ˢ capAnnulus Λ δ ν'

/-- Borel weights with values in `[0,1]` that vanish off the closed caps of radius `δ` about `ν` and
`ν'`, and a Borel function in `L²` of the annulus, extended by zero. -/
structure CapWeights (Λ δ : ℝ) (ν ν' : Sphere) (η η' : Sphere → ℝ) (v : Space → ℂ) : Prop where
  scale : 0 < Λ
  datum : Datum (annulus Λ) v
  borel : Measurable η
  borel' : Measurable η'
  range : ∀ θ, η θ ∈ Icc 0 1
  range' : ∀ θ, η' θ ∈ Icc 0 1
  off : ∀ θ, δ < ‖θ.val - ν.val‖ → η θ = 0
  off' : ∀ θ, δ < ‖θ.val - ν'.val‖ → η' θ = 0

namespace CapWeights

variable {Λ δ : ℝ} {ν ν' : Sphere} {η η' : Sphere → ℝ} {v v' : Space → ℂ}
    (w : CapWeights Λ δ ν ν' η η' v)
include w

theorem swap : CapWeights Λ δ ν' ν η' η v :=
  ⟨w.scale,w.datum,w.borel',w.borel,w.range',w.range,w.off',w.off⟩

theorem change (d : Datum (annulus Λ) v') : CapWeights Λ δ ν ν' η η' v' :=
  ⟨w.scale,d,w.borel,w.borel',w.range,w.range',w.off,w.off'⟩

theorem compact : IsCompact (capPairs Λ δ ν ν') :=
  (capAnnulus_compact w.scale ν).1.prod (capAnnulus_compact w.scale ν').1

theorem nonzero {z : Space × Space} (hz : z ∈ capPairs Λ δ ν ν') : z.1 ≠ 0 ∧ z.2 ≠ 0 :=
  ⟨annulus_ne w.scale hz.1.1,annulus_ne w.scale hz.2.1⟩

/-- One weighted datum `η(ω) h₀(ξ)` is integrable and vanishes off its annular cap. -/
theorem single : Integrable (fun ξ => (η (unit ξ) : ℂ) * v ξ) ∧
    Measurable (fun ξ => (η (unit ξ) : ℂ) * v ξ) ∧
    ∀ ξ ∉ capAnnulus Λ δ ν, (η (unit ξ) : ℂ) * v ξ = 0 := by
  have hm : Measurable fun ξ => (η (unit ξ) : ℂ) :=
    Complex.measurable_ofReal.comp (w.borel.comp unit_measurable)
  refine ⟨?_,hm.mul w.datum.borel,fun ξ hξ => ?_⟩
  · refine (w.datum.integrable (annulus_support w.scale)).mono
      (hm.mul w.datum.borel).aestronglyMeasurable (.of_forall fun ξ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (w.range _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (w.range _).2
  · by_cases h : ξ ∈ annulus Λ
    · rw [w.off _ (not_le.mp fun h' => hξ ⟨h,h'⟩),Complex.ofReal_zero,zero_mul]
    · rw [w.datum.off ξ h,mul_zero]

omit w in
theorem weight_split (η η' : Sphere → ℝ) (v : Space → ℂ) (z : Space × Space) :
    pairWeight η η' v z =
      ((η (unit z.1) : ℂ) * v z.1) * conj ((η' (unit z.2) : ℂ) * v z.2) := by
  rw [pairWeight,map_mul,Complex.conj_ofReal]
  push_cast
  ring

/-- The weight `w` is Borel and integrable, and it vanishes off `𝒫`. -/
theorem weight : Integrable (pairWeight η η' v) ∧ Measurable (pairWeight η η' v) ∧
    ∀ z ∉ capPairs Λ δ ν ν', pairWeight η η' v z = 0 := by
  obtain ⟨i₁,m₁,o₁⟩ := w.single
  obtain ⟨i₂,m₂,o₂⟩ := w.swap.single
  have e : pairWeight η η' v = fun z => ((η (unit z.1) : ℂ) * v z.1) *
      conj ((η' (unit z.2) : ℂ) * v z.2) := funext (weight_split η η' v)
  rw [e]
  refine ⟨i₁.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp i₂),
    (m₁.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (m₂.comp measurable_snd)),
    fun z hz => ?_⟩
  by_cases h : z.1 ∈ capAnnulus Λ δ ν
  · change _ * conj ((η' (unit z.2) : ℂ) * v z.2) = 0
    rw [o₂ z.2 fun h' => hz ⟨h,h'⟩,map_zero,mul_zero]
  · change ((η (unit z.1) : ℂ) * v z.1) * _ = 0
    rw [o₁ z.1 h,zero_mul]

end CapWeights

/-! ### Borel multipliers -/

section Multiplier

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    {P : SpherePhase D} {Λ δ : ℝ} {ν ν' : Sphere} {η η' : Sphere → ℝ} {v v' : Space → ℂ}
    {B : Event → Space × Space → ℂ}

/-- A multiplier that is Borel on the product of the closed slab with a set of frequencies. -/
def BorelMultiplier (S : ℝ) (Q : Set (Space × Space)) (B : Event → Space × Space → ℂ) : Prop :=
  Measurable ((side (Icc 0 S) Space ×ˢ Q).restrict fun p : Event × (Space × Space) => B p.1 p.2)

theorem side_measurable (S : ℝ) : MeasurableSet (side (Icc 0 S) Space) :=
  measurableSet_Icc.prod .univ

/-- The density extended by zero off the closed slab times `𝒫` is Borel, and on the slab it is the
density at every pair of frequencies. -/
theorem density_borel (w : CapWeights Λ δ ν ν' η η' v)
    (hB : BorelMultiplier S (capPairs Λ δ ν ν') B) :
    ∃ Ψ : Event × (Space × Space) → ℂ, Measurable Ψ ∧
      ∀ q ∈ side (Icc 0 S) Space, ∀ z, pairDensity P η η' v B q z = Ψ (q,z) := by
  let A : Set (Event × (Space × Space)) := side (Icc 0 S) Space ×ˢ capPairs Λ δ ν ν'
  have hA : MeasurableSet A := (side_measurable S).prod w.compact.measurableSet
  have hc : ContinuousOn (fun p : Event × (Space × Space) => Complex.exp (Complex.I *
      (Canonical.Φ P p.1 (unit p.2.1) (unit p.2.2) ‖p.2.1‖ ‖p.2.2‖ : ℂ))) A := by
    have hu := joint_continuousOn (PhaseSlab.joint_u (P := P))
    have h₁ : ContinuousOn (fun p : Event × (Space × Space) => P.phase (unit p.2.1) p.1) A :=
      left_continuous (J := Time.Domain.closedInterval hS) (fun _ hz => w.nonzero hz) hu
    have h₂ : ContinuousOn (fun p : Event × (Space × Space) => P.phase (unit p.2.2) p.1) A :=
      right_continuous (J := Time.Domain.closedInterval hS) (fun _ hz => w.nonzero hz) hu
    have n₁ : ContinuousOn (fun p : Event × (Space × Space) => ‖p.2.1‖) A :=
      (continuous_norm.comp (continuous_fst.comp continuous_snd)).continuousOn
    have n₂ : ContinuousOn (fun p : Event × (Space × Space) => ‖p.2.2‖) A :=
      (continuous_norm.comp (continuous_snd.comp continuous_snd)).continuousOn
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn ((n₁.mul h₁).sub (n₂.mul h₂))))
  have m₁ := TransportCap.extend_measurable hA
    (continuousOn_iff_continuous_restrict.mp hc).measurable
  have m₂ := TransportCap.extend_measurable hA hB
  refine ⟨_,m₁.mul ((w.weight.2.1.comp measurable_snd).mul m₂),fun q hq z => ?_⟩
  by_cases hz : z ∈ capPairs Λ δ ν ν'
  · have h : (q,z) ∈ A := ⟨hq,hz⟩
    simp only [Pi.mul_apply,indicator_of_mem h,Function.comp_apply]
    rfl
  · have h : (q,z) ∉ A := fun h => hz h.2
    simp only [Pi.mul_apply,indicator_of_notMem h,zero_mul]
    rw [pairDensity,w.weight.2.2 z hz,zero_mul,mul_zero]

/-- The section integrals of a Borel multiplier form a Borel function on the closed slab, as do the
absolute integrals. Where the absolute integral is infinite the value is zero. -/
theorem section_borel (w : CapWeights Λ δ ν ν' η η' v)
    (hB : BorelMultiplier S (capPairs Λ δ ν ν') B) :
    Measurable ((side (Icc 0 S) Space).restrict (pairSection P η η' v B)) ∧
    Measurable ((side (Icc 0 S) Space).restrict fun q => ∫⁻ z, ‖pairDensity P η η' v B q z‖ₑ) ∧
    ∀ q ∈ side (Icc 0 S) Space,
      (Integrable (pairDensity P η η' v B q) ↔ ∫⁻ z, ‖pairDensity P η η' v B q z‖ₑ < ⊤) ∧
      (∫⁻ z, ‖pairDensity P η η' v B q z‖ₑ = ⊤ → pairSection P η η' v B q = 0) := by
  obtain ⟨Ψ,hΨ,h⟩ := density_borel (P := P) w hB
  have h₁ : (side (Icc 0 S) Space).restrict (pairSection P η η' v B) =
      (side (Icc 0 S) Space).restrict fun q => ∫ z, Ψ (q,z) :=
    funext fun q => integral_congr_ae (.of_forall fun z => h q q.2 z)
  have h₂ : ((side (Icc 0 S) Space).restrict fun q => ∫⁻ z, ‖pairDensity P η η' v B q z‖ₑ) =
      (side (Icc 0 S) Space).restrict fun q => ∫⁻ z, ‖Ψ (q,z)‖ₑ :=
    funext fun q => lintegral_congr fun z => congrArg _ (h q q.2 z)
  refine ⟨?_,?_,fun q hq => ?_⟩
  · rw [h₁]
    exact (hΨ.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Space × Space)))).measurable.comp measurable_subtype_coe
  · rw [h₂]
    exact (hΨ.enorm.lintegral_prod_right'
      (ν := (volume : Measure (Space × Space)))).comp measurable_subtype_coe
  · have hm : AEStronglyMeasurable (pairDensity P η η' v B q) volume := by
      rw [show pairDensity P η η' v B q = fun z => Ψ (q,z) from funext (h q hq)]
      exact (hΨ.comp measurable_prodMk_left).aestronglyMeasurable
    have hi : Integrable (pairDensity P η η' v B q) ↔
        ∫⁻ z, ‖pairDensity P η η' v B q z‖ₑ < ⊤ :=
      ⟨fun h => hasFiniteIntegral_iff_enorm.mp h.2,fun h => ⟨hm,hasFiniteIntegral_iff_enorm.mpr h⟩⟩
    exact ⟨hi,fun h => integral_undef fun h' => (hi.mp h').ne h⟩

/-- The section integral is the integral over `𝒫 = 𝒜_ν × 𝒜_ν'` for the product of the two pulled
back annular measures. -/
theorem section_caps (w : CapWeights Λ δ ν ν' η η' v) (q : Event) :
    pairSection P η η' v B q = ∫ z : capAnnulus Λ δ ν × capAnnulus Λ δ ν',
      pairDensity P η η' v B q ((z.1 : Space),(z.2 : Space))
        ∂(annularMeasure Λ (capAnnulus Λ δ ν)).prod (annularMeasure Λ (capAnnulus Λ δ ν')) ∧
    (Integrable (pairDensity P η η' v B q) ↔
      Integrable (fun z : capAnnulus Λ δ ν × capAnnulus Λ δ ν' =>
        pairDensity P η η' v B q ((z.1 : Space),(z.2 : Space)))
          ((annularMeasure Λ (capAnnulus Λ δ ν)).prod (annularMeasure Λ (capAnnulus Λ δ ν')))) := by
  obtain ⟨h₁,h₂,-⟩ := capAnnulus_compact (δ := δ) w.scale ν
  obtain ⟨h₃,h₄,-⟩ := capAnnulus_compact (δ := δ) w.scale ν'
  obtain ⟨hp,he⟩ := annular_product w.scale h₁.measurableSet h₃.measurableSet h₂ h₄
  have h₀ (z : Space × Space) (hz : z ∉ capAnnulus Λ δ ν ×ˢ capAnnulus Λ δ ν') :
      pairDensity P η η' v B q z = 0 := by
    rw [pairDensity,w.weight.2.2 z hz,zero_mul,mul_zero]
  constructor
  · rw [hp.integral_comp he (pairDensity P η η' v B q)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero h₀).symm
  · refine Iff.trans ?_ (hp.integrable_comp_emb (g := pairDensity P η η' v B q) he).symm
    exact (integrableOn_iff_integrable_of_support_subset fun z hz =>
      by_contra fun h => hz (h₀ z h)).symm

/-- A change of `h₀` on a null set changes no section integral and no absolute section integral, for
every multiplier and at every point, and hence no pairing. -/
theorem section_change (h : v =ᵐ[MeasureTheory.volume] v') (B : Event → Space × Space → ℂ)
    (q : Event) :
    pairSection P η η' v B q = pairSection P η η' v' B q ∧
    ∫⁻ z, ‖pairDensity P η η' v B q z‖ₑ = ∫⁻ z, ‖pairDensity P η η' v' B q z‖ₑ ∧
    (Integrable (pairDensity P η η' v B q) ↔ Integrable (pairDensity P η η' v' B q)) := by
  have h₁ : ∀ᵐ z : Space × Space, pairDensity P η η' v B q z = pairDensity P η η' v' B q z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with z hz hz'
    simp only [pairDensity,pairWeight,hz,hz']
  exact ⟨integral_congr_ae h₁,lintegral_congr_ae (h₁.mono fun z hz => congrArg _ hz),
    integrable_congr h₁⟩

end Multiplier

/-! ### Continuous multipliers with compact support -/

section Compact

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    {P : SpherePhase D} {Λ δ : ℝ} {ν ν' : Sphere} {η η' : Sphere → ℝ} {v : Space → ℂ}
    {K₀ : Set Space} {B : Event → Space × Space → ℂ} (w : CapWeights Λ δ ν ν' η η' v)
    (hK : IsCompact K₀)
    (hB : PairSymbol (Time.Domain.closedInterval hS) K₀ (capPairs Λ δ ν ν') B)
include hB

theorem PairSymbol.borel : BorelMultiplier S (capPairs Λ δ ν ν') B :=
  (continuousOn_iff_continuous_restrict.mp hB.continuous).measurable

include w hK

/-- One constant bounds the multiplier on the slab times `𝒫`, with the bound zero off `K₀`. -/
theorem PairSymbol.bounded : ∃ C, 0 ≤ C ∧ ∀ q ∈ side (Icc 0 S) Space, ∀ z ∈ capPairs Λ δ ν ν',
    ‖B q z‖ ≤ K₀.indicator (fun _ => C) q.2 := by
  have hc : IsCompact ((Icc 0 S ×ˢ K₀) ×ˢ capPairs Λ δ ν ν') :=
    (isCompact_Icc.prod hK).prod w.compact
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (hB.continuous.mono fun p hp =>
    ⟨⟨hp.1.1,mem_univ _⟩,hp.2⟩)
  refine ⟨max C 0,le_max_right _ _,fun q hq z hz => ?_⟩
  by_cases h : q.2 ∈ K₀
  · rw [indicator_of_mem h]
    exact (hC (q,z) ⟨⟨hq.1,h⟩,hz⟩).trans (le_max_left _ _)
  · rw [indicator_of_notMem h,hB.off q hq h z hz,norm_zero]

/-- At every point of the closed slab the frequency integral converges absolutely. -/
theorem PairSymbol.section_integrable {q : Event} (hq : q ∈ side (Icc 0 S) Space) :
    Integrable (pairDensity P η η' v B q) := by
  obtain ⟨C,-,hC⟩ := hB.bounded w hK
  obtain ⟨Ψ,hΨ,h⟩ := density_borel (P := P) w hB.borel
  have hm : AEStronglyMeasurable (pairDensity P η η' v B q) volume := by
    rw [show pairDensity P η η' v B q = fun z => Ψ (q,z) from funext (h q hq)]
    exact (hΨ.comp measurable_prodMk_left).aestronglyMeasurable
  refine (w.weight.1.norm.const_mul (K₀.indicator (fun _ => C) q.2)).mono' hm
    (.of_forall fun z => ?_)
  rw [pairDensity_norm,norm_mul,mul_comm]
  by_cases hz : z ∈ capPairs Λ δ ν ν'
  · exact mul_le_mul_of_nonneg_right (hC q hq z hz) (norm_nonneg _)
  · rw [w.weight.2.2 z hz,norm_zero,mul_zero,mul_zero]

/-- The density is absolutely integrable for the product of `dξ dξ'` with a measure on the slab that
is finite on `[0,S] × K₀`, and the pairing is the integral for the product measure. -/
theorem PairSymbol.integrable {μ : Measure Event} [SFinite μ]
    (hμ : ∀ᵐ q ∂μ, q.1 ∈ Icc 0 S) (hm : μ (Icc 0 S ×ˢ K₀) < ⊤) :
    Integrable (fun p : Event × (Space × Space) => pairDensity P η η' v B p.1 p.2)
      (μ.prod volume) ∧
    pairing P η η' v μ B = ∫ p, pairDensity P η η' v B p.1 p.2 ∂μ.prod volume ∧
    Integrable (pairSection P η η' v B) μ := by
  obtain ⟨C,-,hC⟩ := hB.bounded w hK
  obtain ⟨Ψ,hΨ,h⟩ := density_borel (P := P) w hB.borel
  have hs : ∀ᵐ p ∂μ.prod (volume : Measure (Space × Space)), p.1.1 ∈ Icc 0 S :=
    Measure.quasiMeasurePreserving_fst.ae hμ
  have h₁ : AEStronglyMeasurable (fun p : Event × (Space × Space) =>
      pairDensity P η η' v B p.1 p.2) (μ.prod volume) :=
    hΨ.aestronglyMeasurable.congr (hs.mono fun p hp => (h p.1 ⟨hp,mem_univ _⟩ p.2).symm)
  have h₂ : Integrable ((Icc 0 S ×ˢ K₀).indicator fun _ : Event => C) μ :=
    (integrable_indicator_iff (measurableSet_Icc.prod hK.measurableSet)).mpr
      (integrableOn_const hm.ne)
  have hi : Integrable (fun p : Event × (Space × Space) => pairDensity P η η' v B p.1 p.2)
      (μ.prod volume) := by
    refine (h₂.mul_prod w.weight.1.norm).mono' h₁ (hs.mono fun p hp => ?_)
    rw [pairDensity_norm,norm_mul,mul_comm]
    by_cases hz : p.2 ∈ capPairs Λ δ ν ν'
    · refine mul_le_mul_of_nonneg_right ((hC p.1 ⟨hp,mem_univ _⟩ p.2 hz).trans_eq ?_)
        (norm_nonneg _)
      by_cases hx : p.1.2 ∈ K₀
      · rw [indicator_of_mem hx,indicator_of_mem (show p.1 ∈ Icc 0 S ×ˢ K₀ from ⟨hp,hx⟩)]
      · rw [indicator_of_notMem hx,indicator_of_notMem fun h' => hx h'.2]
    · rw [w.weight.2.2 p.2 hz,norm_zero,mul_zero,mul_zero]
  exact ⟨hi,(integral_prod _ hi).symm,hi.integral_prod_left⟩

/-- The spacetime volume and the volumes of the slices `t ∈ [0,S]` are measures of this kind. -/
theorem PairSymbol.physical : (Integrable (fun p : Event × (Space × Space) =>
      pairDensity P η η' v B p.1 p.2) ((slabVolume D).prod volume) ∧
    Integrable (pairSection P η η' v B) (slabVolume D)) ∧
    ∀ t ∈ Icc 0 S, Integrable (fun p : Event × (Space × Space) =>
        pairDensity P η η' v B p.1 p.2) (((sliceVolume D t).map (Prod.mk t)).prod volume) ∧
      Integrable (pairSection P η η' v B) ((sliceVolume D t).map (Prod.mk t)) := by
  obtain ⟨m₁,m₂⟩ := compact_volumes hS D hK
  have h₁ := hB.integrable (P := P) w hK (slabVolume_mem D) m₁
  refine ⟨⟨h₁.1,h₁.2.2⟩,fun t ht => ?_⟩
  have h₂ : (sliceVolume D t).map (Prod.mk t) (Icc 0 S ×ˢ K₀) < ⊤ := by
    rw [Measure.map_apply measurable_prodMk_left (measurableSet_Icc.prod hK.measurableSet)]
    exact (measure_mono fun x hx => hx.2).trans_lt (m₂ t)
  have h₃ := hB.integrable (P := P) w hK (slice_mem D ht) h₂
  exact ⟨h₃.1,h₃.2.2⟩

end Compact

end Curvature.Aggregation.OrientedGram
