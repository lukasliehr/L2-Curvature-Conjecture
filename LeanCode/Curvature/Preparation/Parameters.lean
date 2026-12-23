import Curvature.Aggregation.PrefixAngular.Fitted
import Curvature.Aggregation.PrefixData.Parameters
import Curvature.LowReference.Choices.Existence
import Curvature.LowReference.SliceData
import Curvature.Main.Preparation
import Curvature.Strategy.Framed.Estimates.Critical
import Curvature.Strategy.PrefixWaves.Implication

/-!
# Initial parameters and fixed prefix parameters

Definition `st:ff208-1:inputs`. `InitialParameters` is the tuple `I`. It consists of the extension
field and of the fixed choices of `st:fm198-2:prepared` and `st:fd152-1:cap-preparation` on one seed
with one pair of inverse witnesses. Over `I` the structure `LowParameters` is field (1) of `P`,
`AngularParameters` is field (2) and `FixedParameters` is `P`. Every uniform witness is stored with
its guarantee. All fields precede the multipliers `C₀`, `M`, `d_*`, the datum, its sign, its size
and its phases. A transported cutoff or a sector which depends on a phase is given by its defining
rule in the domains of the prefix data, so it is not a field here.
-/

open Filter Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Preparation

open Aggregation (normalEnd)
open Aggregation.PrefixAngular (Fitted)
open Aggregation.PrefixData (BaseChoices DomainChoices FullChoices)
open Angular (Space)
open Extension.Classical (Setup)
open Extension.Classical.Final (extensionConstant)
open Initial.Annulus (Parameters)
open LowReference (SliceTolerances)
open Mixed (derivs)
open NormalRecord (CommonPreparation ErrorTolerances Multipliers OpticalNumbers Record
  UnitPreparation)
open Optical.Buffer (SeedBound.Witness)
open Optical.Lapse (prefixRatio)
open Optical.Lapse.FixedExterior (ExteriorCutoff)
open Sobolev (MultiIndex axis)
open Strategy.PrefixWaves (OpticalConstants)
open Terminal (InputChoices ThresholdWitness)
open Terminal.ReferenceBuffer (InitialGuarantee)

universe u

/-! ### Witnesses of the critical lapse theorem -/

section Lapse
open Harmonic (X)
open LeafHessian (HessianData Tolerances)
open Optical.Lapse (NormalData cartesian critical_lapse slab)

/-- Witnesses of `st:a20-reference-lapse:critical` at `K₀` and `R_* = 2^j`: the thresholds `d₀` of
the distortion and `m₀` of the size m, the constants, the admissible Hessian family with its
tolerances, and the uniform estimate at these numbers. -/
structure LapseWitness (K₀ : ℝ) (j : ℕ) where
  d₀ : ℝ
  m₀ : ℝ
  C : ℝ
  K : ℝ
  family : ℝ → ℝ
  γ : ℝ
  β : ℝ
  positive : 0 < d₀ ∧ 0 < m₀ ∧ 1 ≤ C ∧ 1 ≤ K
  tolerances : Tolerances family γ β
  estimates : ∀ {s m : ℝ} (D : NormalData s m) (ε M d : ℝ), ε ∈ Ioc (0:ℝ) 1 → 1 ≤ M → m = M*ε →
    m ≤ m₀ → d ∈ Icc 0 d₀ →
    (∀ t ∈ Icc 0 s, Tendsto (fun x => D.n (t,x)) (cocompact X) (𝓝 1)) → D.EnergyPath →
    D.initialError ≤ ENNReal.ofReal (K₀*ε) → D.distortion ≤ ENNReal.ofReal d →
      (∀ {t : ℝ} (ht : t ∈ Icc 0 s), HessianData cartesian (D.leafBasis ht)
        (D.leaf_riemannian ht) (max 2 (2^j)) K γ β) ∧
      (∀ z ∈ slab s, 1/2 ≤ D.n z ∧ D.n z ≤ 1) ∧ (∀ z ∈ slab s, |1 - D.n z| ≤ C*m^2) ∧
      (∀ t ∈ Icc 0 s, D.criticalSlice t ≤ ENNReal.ofReal (C*m)) ∧
      ∀ r ∈ Ioc 0 s, D.criticalMixed r ≤ ENNReal.ofReal (C*m)

/-- The witnesses exist, by `st:a20-reference-lapse:critical`. -/
theorem exists_lapseWitness {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (j : ℕ) : Nonempty (LapseWitness K₀ j) := by
  obtain ⟨d₀,m₀,C,K,N,γ,β,h₁,h₂,h₃,h₄,h₅,H⟩ := critical_lapse hK₀ j
  exact ⟨⟨d₀,m₀,C,K,N,γ,β,⟨h₁,h₂,h₃,h₄⟩,h₅,H⟩⟩

end Lapse

/-! ### The tuple `I` -/

/-- **Definition** `st:ff208-1:inputs`, the dependent tuple `I`. The type of `annulus` makes the
annulus witnesses, the type of `thresholds` the seed common to all choices. -/
structure InitialParameters where
  /-- Item 1, the choice of the extension parameters. -/
  extension : Extension.Classical.Choices
  /-- Item 1, the selected extension at these parameters. It determines `δ_*`, the low constant
  `C_ext⁰` and the order families. -/
  setup : Setup extension
  /-- Item 2, one family of full annulus witnesses, the cutoff and `η₀ ∈ (0,δ_*)`. -/
  annulus : Parameters setup
  /-- Item 2, the common cap preparation with the rotation cover, the strip improvement witness, the
  graph threshold, `C_data`, the cutoffs, the profiles and the geometry exponent, and one pair of
  uniform inverse witnesses of `st:active-inverse:selected:main` at these choices. -/
  choices : Strategy.Provisional.Choices annulus
  /-- The remaining witnesses of `st:fm198-2:prepared` on the same seed. -/
  thresholds : ThresholdWitness choices.seed
  /-- The sectional estimates use the real order-64 profile of the strips. -/
  heat : choices.seed.heat = choices.seed.strip.dyadic.profiles

namespace InitialParameters

variable (I : InitialParameters)

/-- The extension field `E`, with its estimates on every admissible datum of size below `δ_*`. -/
def field : Main.ExtensionData := .ofSetup I.setup

/-- The fixed choices of `st:fm198-2:prepared`. The seed and the exponent are those of the cap
preparation. -/
def input : InputChoices I.annulus := .ofPreparation I.choices.toPreparation I.thresholds

/-- The extension field has the choices of `I` and the low constant of the extension theorem, with
`δ_* ∈ (0,1]` and `C_ext⁰ > 0`. -/
theorem field_spec : I.field.choices = I.extension ∧ I.field.C₀ = extensionConstant I.setup.C_low ∧
    I.setup.δ_star ∈ Ioc (0:ℝ) 1 ∧ 0 < I.field.C₀ :=
  ⟨rfl,rfl,I.setup.δ_star_range,I.field.positive⟩

/-- Both preparations have the same seed, exponent and graph threshold. The exponent is in
`(0,1/2)`. The strip constants satisfy `C_data ≥ 1` and `C_p ≥ √2 C_data`, with one improvement
witness at `C_p`. The common profile of the strips, the cap and the sections has order 64. -/
theorem shared : (I.input.seed = I.choices.seed ∧ I.input.β = I.choices.β ∧
      I.input.ε₁ = I.choices.threshold ∧ I.choices.β ∈ Ioo (0:ℝ) (1/2)) ∧
    (1 ≤ I.choices.seed.strip.Cdata ∧
      √2 * I.choices.seed.strip.Cdata ≤ I.choices.seed.strip.Cp) ∧
    Initial.Improvement.Witness I.annulus I.choices.seed.strip.Cp I.choices.seed.strip.D₀
      I.choices.seed.strip.CL I.choices.seed.strip.CG I.choices.seed.strip.εL ∧
    I.choices.seed.heat.N = 64 ∧ I.choices.seed.heat.n = I.choices.seed.strip.dyadic.n := by
  refine ⟨⟨rfl,rfl,rfl,I.choices.range⟩,⟨I.input.constants.1.1,I.input.constants.2.1.1⟩,
    I.input.constants.2.2.1,?_,?_⟩
  · rw [I.heat]
    exact I.choices.toPreparation.profiles.1
  · rw [I.heat]
    rfl

end InitialParameters

/-! ### Field (1) of `P` -/

/-- The numbers of item 2 of `st:fd180-5:choices` are those of the full witnesses of
`st:a28-optical-prefix:main`: `d_opt = d₀`, `η_opt = η₀` and the same `h`, `C_br`, `C_opt`, `K_W`
and `η_*`. The number `h₀` is `w.bootstrap.size`. -/
structure SameWitnesses (O : OpticalNumbers) (w : OpticalConstants) : Prop where
  distortion : O.dopt = w.record.distortion
  continuation : O.h = w.h
  threshold : O.ηopt = w.threshold
  broad : O.Cbr = w.bootstrap.broad
  linear : O.Copt = w.linear
  wave : O.K = w.wave
  weight : O.η = ProductSlab.η₀ w.wave

/-- The numbers obtained from the witnesses satisfy these equalities. -/
theorem sameWitnesses_numbers (w : OpticalConstants) (af : ℝ)
    (k : Strategy.Provisional.RecordConstants) : SameWitnesses (w.numbers af k) w :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- **Definition** `st:ff208-1:inputs`, the fixed parameters `P(1)` over `I`. -/
structure LowParameters (I : InitialParameters) where
  /-- Items (1)–(3) of `st:fd180-5:choices` with `d_buf`, `C_buf`, `C_prep`, `d_ext`, `m_ext`,
  `a_q`, `d_low` and `η_low`. -/
  common : CommonPreparation I.annulus
  /-- Their conditions, among them `C_prep ≥ max(2,2C_buf)`. The threshold `a_q` concerns
  `C₀Mε`. -/
  prepared : common.Admissible.{u}
  /-- The cap preparation and the pair of inverse witnesses are those of `I`. -/
  choices_eq : common.low.choices = I.choices
  /-- The prepared input is that of `I`. -/
  input_eq : common.cap.input = I.input
  /-- `d_buf` and `C_buf` are witnesses of `st:a20-reference-buffer:main`(1). -/
  initial : InitialGuarantee common.cap.input common.cap.buffer
  /-- The full uniform witnesses of `st:a28-optical-prefix:main` at these very parameters. -/
  optical : OpticalConstants
  guarantee : optical.Guarantee.{u} common.low.choices common.low.K₀
  same : SameWitnesses common.optical optical
  /-- One admissible Euclidean Hessian family and then the two tolerances of
  `st:fm179-2:slice-data`(2), with the tests for the inverse, the Hessian constants and the
  differentiated lapse. -/
  family : ℝ → ℝ
  γ : ℝ
  β : ℝ
  tolerances : SliceTolerances family γ β
  /-- The witnesses of `st:a20-reference-lapse:critical` at `K₀` and the coefficient radius
  `R_b`. -/
  lapse : LapseWitness common.low.K₀ common.low.exterior.jb
  /-- `d_low` is at most the distortion bounds of the exterior, `d_ext` and the one of the lapse. -/
  distortion_le : common.input.dlow ≤
    min common.low.exterior.d₀ (min common.cap.dext lapse.d₀)
  /-- `η_low` is at most the size bounds of the exterior, `m_ext` and the one of the lapse. Since
  `m ≤ η`, these are bounds on m. -/
  size_le : common.input.ηlow ≤ min common.low.exterior.m₀ (min common.cap.mext lapse.m₀)
  /-- The radial choices of `st:zp-s147:prefix-data`(3): the normal exterior parameters at
  `Λ_g ≥ 2e²` with the coefficient witnesses and then the phase witnesses at affine radius `3/2`,
  the radii `R₀`, `R₁`, `R = 2R₁` and the fixed radial profile of `χ₀ = ι` and `ϑ`. -/
  base : BaseChoices I.annulus
  low_eq : base.low = common.low
  /-- `d_low` and `η_low` are the thresholds of `d_*`, of `C₀Mε` and separately of `M²ε`. -/
  thresholds_eq : base.tolerance = common.input.dlow ∧ base.optical = common.input.ηlow ∧
    base.energy = common.input.ηlow
  /-- `η_low` is also at most the threshold `η_ext` of the phase witnesses. -/
  exterior_le : common.input.ηlow ≤ base.ηext
  /-- The bound and the threshold of `st:gp2-s147-buffer:seed` for the seed of `I`. -/
  seed : SeedBound.Witness base.low.choices.seed
  /-- The bound `B_q ≥ 1` of `1 - χ₀` through order four, including its value. -/
  Bq : ℝ
  one_le_Bq : 1 ≤ Bq
  outer : ExteriorCutoff (normalEnd base.R₀) Bq base.R₁ fun x => ((1 - base.χ₀ x : ℝ) : ℂ)

namespace LowParameters

variable {I : InitialParameters} (P : LowParameters.{u} I)

/-- The companion `ϖ = χ_{5R/2,3R}` of `st:fd093-1:profiles`. -/
def companion : Space → ℝ := Optical.Buffer.cutoff (5 * P.base.R / 2) (3 * P.base.R)

/-- The parameters of `D₀` at `Λ_g = 2e²`, with the exponent of `I`, the seed bound and the `C_br`
of the optical witnesses. -/
def domain (h : P.base.Λ = prefixRatio) : DomainChoices I.annulus :=
  { P.base with
    ratio := h
    exponent := I.choices.β
    exponent_mem := I.choices.range
    seed := P.seed
    Cbr := P.common.optical.Cbr
    one_le_Cbr := P.prepared.optical.one_le_Cbr }

/-- With error tolerances at these low parameters `P(1)` gives a fixed preparation of
`st:fd180-6:numbers`. -/
def unit {T : ErrorTolerances} (hT : T.Admissible.{u} P.common.low P.common.input) :
    UnitPreparation.{u} I.annulus := .standard P.prepared hT P.initial

theorem domain_spec (h : P.base.Λ = prefixRatio) : (P.domain h).toBaseChoices = P.base ∧
    (P.domain h).exponent = I.choices.β ∧ (P.domain h).Cbr = P.optical.bootstrap.broad ∧
    (P.domain h).ψ = P.companion := ⟨rfl,rfl,P.same.broad,rfl⟩

/-- The multipliers and constants: `d_buf > 0`, `C_buf ≥ 1`, `C_I = C_buf`,
`C_prep ≥ max(2,2C_buf)` and `K₀ ≥ max(1,C_ext⁰,K_out)`. -/
theorem constants : (0 < P.common.cap.buffer.dbuf ∧ 1 ≤ P.common.cap.buffer.Cbuf ∧
      P.common.low.CI = P.common.cap.buffer.Cbuf) ∧
    max 2 (2 * P.common.cap.buffer.Cbuf) ≤ P.common.low.Cprep ∧
    max 1 (max I.field.C₀ P.common.low.exterior.K) ≤ P.common.low.K₀ :=
  ⟨⟨P.common.cap.buffer.pos,P.common.cap.buffer.one_le,P.prepared.cap.frame⟩,P.prepared.cap.prep,
    P.prepared.cap.reference⟩

/-- All upper bounds of the positive number `d_low`. -/
theorem dlow_le : 0 < P.common.input.dlow ∧ P.common.input.dlow ≤ 1 ∧
    P.common.input.dlow ≤ P.optical.record.distortion ∧
    P.common.input.dlow ≤ P.common.low.exterior.d₀ ∧ P.common.input.dlow ≤ P.common.cap.dext ∧
    P.common.input.dlow ≤ P.lapse.d₀ := by
  have h := le_min_iff.mp P.prepared.input.dlow_le
  have h' := le_min_iff.mp P.distortion_le
  exact ⟨P.prepared.input.dlow_pos,h.1,h.2.trans_eq P.same.distortion,h'.1,
    (le_min_iff.mp h'.2).1,(le_min_iff.mp h'.2).2⟩

/-- All upper bounds of the positive number `η_low`. -/
theorem ηlow_le : (0 < P.common.input.ηlow ∧ P.common.input.ηlow ≤ 1) ∧
    P.common.input.ηlow ≤ P.optical.threshold ∧
    P.common.input.ηlow ≤ P.common.optical.η / P.common.optical.K ∧
    P.common.input.ηlow ≤ P.common.optical.η ∧ P.common.input.ηlow ≤ P.common.low.exterior.m₀ ∧
    P.common.input.ηlow ≤ P.common.cap.mext ∧ P.common.input.ηlow ≤ P.lapse.m₀ ∧
    P.common.input.ηlow ≤ P.base.ηext := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp P.prepared.input.ηlow_le
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₂
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp P.size_le
  exact ⟨⟨P.prepared.input.ηlow_pos,h₁⟩,h₂.trans_eq P.same.threshold,(le_min_iff.mp h₃).1,
    (le_min_iff.mp h₃).2,h₄,(le_min_iff.mp h₅).1,(le_min_iff.mp h₅).2,P.exterior_le⟩

/-- On a normal record at these low parameters the test `C₀Mε ≤ η_low` bounds the size m by the
bounds of the exterior, `m_ext` and the bound of the lapse, and gives `K_W m ≤ η_*`. -/
theorem size_tests {μ : Multipliers P.common.low} {ε : ℝ} (N : Record.{u} μ ε)
    (h : N.q.η ≤ P.common.input.ηlow) : N.q.m ≤ P.common.low.exterior.m₀ ∧
      N.q.m ≤ P.common.cap.mext ∧ N.q.m ≤ P.lapse.m₀ ∧
        P.common.optical.K * N.q.m ≤ P.common.optical.η := by
  obtain ⟨-,-,h₁,-,h₂,h₃,h₄,-⟩ := P.ηlow_le
  have hm := N.q.m_le_η.trans h
  refine ⟨hm.trans h₂,hm.trans h₃,hm.trans h₄,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (one_pos.trans_le P.prepared.optical.one_le_K)).mp (hm.trans h₁)

/-- The radii: `Λ_g ≥ 2e² ≥ 2`, `R₀ ≥ max(R_b,R_p,R_ext)`, `R₁ > 2R₀`, `R = 2R₁` is dyadic and at
least `R_ext`, `3/2+√Λ_g` and `(18Λ_gC_gC_e)²`. -/
theorem radii : (2 * Real.exp 2 ≤ P.base.Λ ∧ 2 ≤ P.base.Λ) ∧
    max (Exterior.radius P.common.low.exterior.jb) (max (Exterior.radius P.common.low.exterior.jp)
      P.base.ext.Rext) ≤ P.base.R₀ ∧
    (2 * P.base.R₀ < P.base.R₁ ∧ P.base.R = 2 * P.base.R₁ ∧ ∃ m : ℕ, P.base.R = 2 ^ m) ∧
    max P.base.ext.Rext (max (3/2 + √P.base.Λ) ((18 * P.base.Λ * P.base.ext.coef 0 *
      ((Optical.Lapse.prefixParameters I.setup).K + √2)) ^ 2)) ≤ P.base.R := by
  have h : 2 * Real.exp 2 ≤ P.base.Λ := P.base.ratio_le
  have h₁ : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hr := P.base.radii
  rw [P.low_eq] at hr
  exact ⟨⟨h,by linarith⟩,max_le hr.2.1.1 (max_le hr.2.1.2 hr.1.2),hr.2.2.1,hr.2.2.2⟩

/-- `B_q` bounds the values and all partial derivatives of `1 - χ₀` through order four on the whole
space. In the ball of radius `2R₁` they are zero. -/
theorem outer_bound (γ : MultiIndex 3) (hγ : ∑ i, γ i ≤ 4) (x : Space) :
    ‖derivs axis γ (fun y => ((1 - P.base.χ₀ y : ℝ) : ℂ)) x‖ ≤ P.Bq := by
  by_cases hx : P.base.R₀ < ‖x‖
  · exact P.outer.bound γ hγ x hx
  · have hr := P.radii.2.2.1
    have h₀ : 0 < P.base.R₀ := lt_of_lt_of_le (by norm_num) (P.base.radii.1.1.trans P.base.start)
    have hR : ‖x‖ < P.base.R := by linarith [hr.1, hr.2.1, not_lt.mp hx]
    have he : (fun y => ((1 - P.base.χ₀ y : ℝ) : ℂ)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds hR)] with y hy
      rw [P.base.cutoffs_spec.2.2.2.1 y hy.le,sub_self,Complex.ofReal_zero]
    have hz (vs : List Space) : Sobolev.directional vs (fun _ : Space => (0:ℂ)) = fun _ => 0 := by
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        rw [Sobolev.directional,ih]
        funext y
        simp
    rw [derivs,(Sobolev.directional_congr he _).eq_of_nhds,hz,norm_zero]
    exact zero_le_one.trans P.one_le_Bq

/-- The companion is smooth with values in `[0,1]`, so its value bound is one. It is one for
`|x| ≤ 5R/2` and zero for `|x| ≥ 3R`. -/
theorem companion_spec : ContDiff ℝ ∞ P.companion ∧
    (∀ x, P.companion x ∈ Icc (0:ℝ) 1 ∧ |P.companion x| ≤ 1) ∧
    (∀ x, ‖x‖ ≤ 5 * P.base.R / 2 → P.companion x = 1) ∧
      ∀ x, 3 * P.base.R ≤ ‖x‖ → P.companion x = 0 := by
  have hR : 0 < P.base.R := P.base.ext.R_pos
  have h₁ : 0 < 5 * P.base.R / 2 := by positivity
  have h₂ : 5 * P.base.R / 2 < 3 * P.base.R := by linarith
  refine ⟨Optical.Buffer.cutoff_smooth _ _,fun x => ?_,
    fun x hx => Optical.Buffer.cutoff_one h₁ h₂ (mem_closedBall_zero_iff.mpr hx),
    fun x hx => Optical.Buffer.cutoff_zero h₁ h₂ hx⟩
  have h : P.companion x ∈ Icc (0:ℝ) 1 := Optical.Buffer.cutoff_mem _ _ x
  exact ⟨h,(abs_of_nonneg h.1).trans_le h.2⟩

end LowParameters

/-! ### Field (2) of `P` -/

/-- **Definition** `st:ff208-1:inputs`, the fixed parameters `P(2)` over `P(1)`. They are the
parameters of `st:fd147-3:parameters` over the choices `P(1)` at the comparison `Λ_g = 2e²` of that
definition. The full parameters contain the angular witnesses for `{-4,…,3}`, which are restricted
to `{-3,…,3}`, the comparison numbers with their guarantees and the cap systems. -/
structure AngularParameters {I : InitialParameters} (P : LowParameters.{u} I) where
  ratio : P.base.Λ = prefixRatio
  full : FullChoices.{u} I.annulus
  domain_eq : full.toDomainChoices = P.domain ratio
  /-- The assembly parameters are witnesses of `st:fd147-3:angular`: they give the angular records
  on all sufficiently small data. -/
  fitted : Fitted.{u} full.toIndividualChoices

/-- **Definition** `st:ff208-1:inputs`, the fixed parameters `P` over `I`. -/
structure FixedParameters (I : InitialParameters) where
  low : LowParameters.{u} I
  angular : AngularParameters low

namespace AngularParameters

variable {I : InitialParameters} {P : LowParameters.{u} I} (Q : AngularParameters P)

/-- The parameters `P(2)` have the choices of `P(1)`: the same low parameters, radii, cutoffs,
exponent and `C_br`, at `Λ_g = 2e²`. The assembly has the output radius `R` and the cutoffs `χ₀`
and `ϑ`. The two lists of powers are `{-4,…,3}` and `{-3,…,3}`, with the same numerical
witnesses. -/
theorem same : (Q.full.toBaseChoices = P.base ∧ Q.full.low = P.common.low ∧
      Q.full.low.choices = I.choices ∧ Q.full.Λ = 2 * Real.exp 2) ∧
    (Q.full.exponent = I.choices.β ∧ Q.full.Cbr = P.optical.bootstrap.broad) ∧
    (Q.full.assembly.R = P.base.R ∧ Q.full.assembly.ι = P.base.χ₀ ∧
      Q.full.assembly.ϑ = P.base.ϑ) ∧
    ((∀ a, a ∈ Q.full.tests.powers ↔ ∃ n : ℤ, n ∈ Icc (-4) 3 ∧ (n : ℝ) = a) ∧
      ∀ a, a ∈ Q.full.restricted.powers ↔ ∃ n : ℤ, n ∈ Icc (-3) 3 ∧ (n : ℝ) = a) := by
  have h : Q.full.toBaseChoices = P.base :=
    congrArg DomainChoices.toBaseChoices Q.domain_eq
  have h₁ : Q.full.low = P.common.low := (congrArg BaseChoices.low h).trans P.low_eq
  have h₂ := Q.full.assembly_eq
  exact ⟨⟨h,h₁,(congrArg NormalRecord.Low.choices h₁).trans P.choices_eq,Q.full.ratio⟩,
    ⟨congrArg DomainChoices.exponent Q.domain_eq,
      (congrArg DomainChoices.Cbr Q.domain_eq).trans P.same.broad⟩,
    ⟨h₂.1.trans (congrArg BaseChoices.R h),h₂.2.1.trans (congrArg BaseChoices.χ₀ h),
      h₂.2.2.1.trans (congrArg BaseChoices.ϑ h)⟩,Q.full.restricted_spec.1⟩

end AngularParameters
end Curvature.Preparation
