import Curvature.LowReference.Choices.Cap
import Curvature.LowReference.Prefix.WaveRecord
import Curvature.Strategy.PrefixWaves.AnnularWave

/-!
# Optical constants and input tolerances

Definition `st:fd180-5:choices`, items 2 and 3. `OpticalNumbers` holds `d_opt, h, η_opt, C_br,
C_opt, K_W, η_*`, the constants and the threshold `a_f` of `st:fd152-4:face-inputs`, and `C_H, C₄`.
The condition `OpticalNumbers.Implication` is the one uniform implication of the text. Its domain
are all normal records over the fixed low choices, for all `C₀`, M, `d_*`, sizes, signs, data and
intervals, so that the numbers precede the multipliers. Its conclusions `OpticalConclusions` are the
three running rows, the dispersion and alignment bounds, the two traces of the frame Hessian with
the linear bound `C_opt η`, the fixed-face wave data at comparison two, both completed evolutions on
every cut of positive length and the cap norms at every single time. No bound of a spectral error
enters.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Angular (Space Sphere)
open Dispersive (Aligned)
open Initial.Annulus (Parameters)
open Optical.NormalData (Sign)
open ProductSlab (CommonChart Window chartWeight)
open Strategy.PrefixWaves (CapNorms CutWaves cap_norms wave_cuts)
open Strategy.Provisional (RecordConstants runningRow)
open Strichartz (frameH)
open Strichartz.FixedFace (WaveData)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Item 2 of `st:fd180-5:choices`, the numbers `d_opt, h, η_opt, C_br, C_opt`, `K = K_W` and `η =
η_*`, the constants `faces` and the threshold `a_f` of `st:fd152-4:face-inputs`, and `C_H, C₄`. -/
structure OpticalNumbers where
  dopt : ℝ
  h : ℝ
  ηopt : ℝ
  Cbr : ℝ
  Copt : ℝ
  K : ℝ
  η : ℝ
  faces : RecordConstants
  af : ℝ
  CH : ℝ≥0
  C₄ : ℝ≥0

/-- The conclusions of the uniform implication on the product of one normal record, in the
orientation of its frame. All fields refer to the original cap pair, frame and phases `u_σ`, with
`v_σ = σu_σ` in `dispersive` and `aligned`. The field `cuts` contains both completed evolutions of
`st:restart:completed-wave:evolution` at the constant `100(10⁴K_W²) = 10⁶K_W²` on every positive
cut, and the vanishing of all integrals over a single time. The section bounds and the cap norms
hold at every single time. -/
structure OpticalConclusions (O : OpticalNumbers) {L : Low p} {μ : Multipliers L} {ε : ℝ}
    (N : Record.{u} μ ε) : Prop where
  /-- `X_i(r) ≤ C_br η` for `0 ≤ r ≤ S`. -/
  rows : ∀ i, ∀ r ∈ Icc 0 N.S,
    runningRow N.datum.geometry.transported i r ≤ ENNReal.ofReal (O.Cbr * N.q.η)
  /-- `C_br η ≤ h/4`. -/
  size : O.Cbr * N.q.η ≤ O.h / 4
  /-- (D1)–(D5) at `1/800`. -/
  dispersive : ∀ σ : Sign, (N.family σ).Hypotheses (Icc 0 N.S) (1/800)
  /-- The alignment at `1/2400`. -/
  aligned : ∀ σ : Sign, Aligned (N.family σ) (Icc 0 N.S) (1/2400)
  /-- (Ht) for `H_{ik} = e_i(e_k u_σ)` in `L²(dA_t)` of every section. -/
  sections : ∀ (σ : Sign) (i k : Fin 3) (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 N.S,
    eLpNorm (fun q => frameH N.uniform.setting (N.phases.joint σ) i k (q,θ)) 2
      ((N.phases.signed σ θ).sectionArea t v) ≤ ENNReal.ofReal (O.Copt * N.q.η)
  /-- (H4) in `L⁴(n dt dA_t)` of every face. -/
  faces : ∀ (σ : Sign) (i k : Fin 3) (θ : Sphere) (v : ℝ),
    eLpNorm (fun q => frameH N.uniform.setting (N.phases.joint σ) i k (q,θ)) 4
      (N.phases.face σ θ v) ≤ ENNReal.ofReal (O.Copt * N.q.η)
  /-- The fixed-face data at comparison two with `K_W m`, `β` and the graph weight `η_*`. -/
  wave : WaveData N.datum.geometry.labelled 2 O.K ε μ.M O.η
  cuts : ∀ W : Window N.S,
    ∃ hc : CommonChart N.datum.geometry.labelled W 2 O.K ε μ.M O.η, CutWaves hc
  caps : ∀ t : Icc 0 N.S, CapNorms wave.chart.leafMetrics (chartWeight O.η) t

/-- The wave estimates on the cuts and the cap norms follow from the fixed-face data, by
`st:fd152-4:wave-cuts` and `depth:annular-wave`. -/
theorem OpticalConclusions.of_wave {O : OpticalNumbers} {L : Low p} {μ : Multipliers L} {ε : ℝ}
    {N : Record.{u} μ ε}
    (hr : ∀ i, ∀ r ∈ Icc 0 N.S,
      runningRow N.datum.geometry.transported i r ≤ ENNReal.ofReal (O.Cbr * N.q.η))
    (hs : O.Cbr * N.q.η ≤ O.h / 4)
    (hd : ∀ σ : Sign, (N.family σ).Hypotheses (Icc 0 N.S) (1/800))
    (ha : ∀ σ : Sign, Aligned (N.family σ) (Icc 0 N.S) (1/2400))
    (h₂ : ∀ (σ : Sign) (i k : Fin 3) (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 N.S,
      eLpNorm (fun q => frameH N.uniform.setting (N.phases.joint σ) i k (q,θ)) 2
        ((N.phases.signed σ θ).sectionArea t v) ≤ ENNReal.ofReal (O.Copt * N.q.η))
    (h₄ : ∀ (σ : Sign) (i k : Fin 3) (θ : Sphere) (v : ℝ),
      eLpNorm (fun q => frameH N.uniform.setting (N.phases.joint σ) i k (q,θ)) 4
        (N.phases.face σ θ v) ≤ ENNReal.ofReal (O.Copt * N.q.η))
    (hw : WaveData N.datum.geometry.labelled 2 O.K ε μ.M O.η) : OpticalConclusions O N where
  rows := hr
  size := hs
  dispersive := hd
  aligned := ha
  sections := h₂
  faces := h₄
  wave := hw
  cuts := wave_cuts hw
  caps t := cap_norms hw.chart.leafMetrics hw.chart.slope _ t

/-- On a normal record the comparison constant of the fixed-face data can be replaced by two. It
enters these data only through the comparison of the metrics, and `I/2 ≤ g_t ≤ 2I` holds on the
product. So the data of `st:a28-optical-prefix:main` at `2e^{2d_*}` give the field `wave`. -/
theorem Record.wave_two {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)
    {Λ K M η : ℝ} (h : WaveData N.datum.geometry.labelled Λ K ε M η) :
    WaveData N.datum.geometry.labelled 2 K ε M η :=
  { h with
    cut := { h.cut with
      one_le_lam := one_le_two
      metric := fun r x v => by
        have h₁ := N.metric_two r.property x v
        rw [Strategy.PrefixWaves.labelled_form]
        exact ⟨(congrArg (· * ‖v‖^2) (one_div (2:ℝ)).symm).trans_le h₁.1,h₁.2⟩ } }

namespace OpticalNumbers

/-- The uniform implication of item 2 at the choices P of item 1 and the threshold `a_q` of item 3.
It covers every normal record over the low choices of P, for all multipliers `C₀`, M, `d_*`, all
sizes `ε`, both signs and all intervals, with `d_* ≤ d_opt`, `max(η,β) ≤ η_opt`, `η ≤ a_q` and
`ε_in ≤ ε₀`. -/
def Implication (O : OpticalNumbers) (P : CapChoices p) (aq : ℝ) : Prop :=
  ∀ {μ : Multipliers P.low} {ε : ℝ} (N : Record.{u} μ ε), μ.d ≤ O.dopt →
    max N.q.η N.q.β ≤ O.ηopt → N.q.η ≤ aq → N.capSize ≤ P.ε₀ → OpticalConclusions O N

/-- The conditions of item 2 at the choices P of item 1 and the threshold `a_q` of item 3. -/
structure Admissible (O : OpticalNumbers) (P : CapChoices p) (aq : ℝ) : Prop where
  dopt_pos : 0 < O.dopt
  h_pos : 0 < O.h
  ηopt_pos : 0 < O.ηopt
  one_le_Cbr : 1 ≤ O.Cbr
  one_le_Copt : 1 ≤ O.Copt
  one_le_K : 1 ≤ O.K
  /-- `0 < η_* ≤ (40K_W·10⁴K_W²)⁻¹`. -/
  weight : O.η ∈ Ioc (0:ℝ) (40 * O.K * (10 ^ 4 * O.K ^ 2))⁻¹
  uniform : O.Implication.{u} P aq
  af_pos : 0 < O.af
  /-- `a_f` and `faces` are witnesses of `st:fd152-4:face-inputs` at the distortion bound one,
  `C_br` and the angular witnesses of item 1. The comparisons by two are part of the guarantee. -/
  records : FaceGuarantee P.low.choices P.CA O.Cbr O.af O.faces
  /-- `C_H` and `C₄` bound the traces for `η ≤ 1`. -/
  traces : O.Copt ≤ O.CH ∧ O.Copt ≤ O.C₄

/-- `C_ray = max(C_br,C_cap)`. -/
def Cray (O : OpticalNumbers) (P : CapChoices p) : ℝ := max O.Cbr P.Ccap

variable {O : OpticalNumbers} {P : CapChoices p} {aq : ℝ}

theorem one_le_Cray : 1 ≤ O.Cray P := P.one_le_Ccap.trans (le_max_right _ _)

theorem Implication.mono {b : ℝ} (h : O.Implication.{u} P aq) (hb : b ≤ aq) :
    O.Implication.{u} P b := fun N h₁ h₂ h₃ => h N h₁ h₂ (h₃.trans hb)

/-- For `η ≤ 1` the constants `C_H` and `C₄` bound the two traces of the conclusions. -/
theorem Admissible.trace_bounds (h : O.Admissible.{u} P aq) {L : Low p} {μ : Multipliers L}
    {ε : ℝ} {N : Record.{u} μ ε} (H : OpticalConclusions O N) :
    (∀ (σ : Sign) (i k : Fin 3) (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 N.S,
      eLpNorm (fun q => frameH N.uniform.setting (N.phases.joint σ) i k (q,θ)) 2
        ((N.phases.signed σ θ).sectionArea t v) ≤ O.CH) ∧
    ∀ (σ : Sign) (i k : Fin 3) (θ : Sphere) (v : ℝ),
      eLpNorm (fun q => frameH N.uniform.setting (N.phases.joint σ) i k (q,θ)) 4
        (N.phases.face σ θ v) ≤ O.C₄ := by
  have key {C : ℝ≥0} (hC : O.Copt ≤ C) : ENNReal.ofReal (O.Copt * N.q.η) ≤ C := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal
    exact (mul_le_of_le_one_right (zero_le_one.trans h.one_le_Copt) N.unit).trans hC
  exact ⟨fun σ i k θ v t ht => (H.sections σ i k θ v t ht).trans (key h.traces.1),
    fun σ i k θ v => (H.faces σ i k θ v).trans (key h.traces.2)⟩

end OpticalNumbers

/-- Item 3 of `st:fd180-5:choices`, the threshold `a_q` of `st:fd152-4:prefix-inputs` and the common
bounds `d_low`, `η_low`. -/
structure InputTolerances where
  aq : ℝ
  dlow : ℝ
  ηlow : ℝ

namespace InputTolerances

/-- The conditions of item 3. The bound `η_low` is imposed separately on `η` and on `β = M²ε`. -/
structure Admissible (T : InputTolerances) (P : CapChoices p) (O : OpticalNumbers) : Prop where
  aq_pos : 0 < T.aq
  /-- `a_q` is a witness of `st:fd152-4:prefix-inputs` for the preparation of item 1. -/
  qualitative : QualitativeGuarantee.{u} P.low.choices T.aq
  dlow_pos : 0 < T.dlow
  dlow_le : T.dlow ≤ min 1 O.dopt
  ηlow_pos : 0 < T.ηlow
  ηlow_le : T.ηlow ≤ min 1 (min O.ηopt (min (O.η / O.K) O.η))

variable {T : InputTolerances} {P : CapChoices p} {O : OpticalNumbers}

/-- Smaller positive bounds are again admissible. -/
theorem Admissible.lower (h : T.Admissible.{u} P O) {d η : ℝ} (hd : 0 < d) (hη : 0 < η)
    (h₁ : d ≤ T.dlow) (h₂ : η ≤ T.ηlow) :
    (⟨T.aq,d,η⟩ : InputTolerances).Admissible.{u} P O :=
  ⟨h.aq_pos,h.qualitative,hd,h₁.trans h.dlow_le,hη,h₂.trans h.ηlow_le⟩

/-- The list of the upper bounds in item 3 is positive, so the bounds exist. -/
theorem bounds_pos {aq : ℝ} (hO : O.Admissible.{u} P aq) :
    0 < min 1 O.dopt ∧ 0 < min 1 (min O.ηopt (min (O.η / O.K) O.η)) :=
  ⟨lt_min one_pos hO.dopt_pos,lt_min one_pos (lt_min hO.ηopt_pos (lt_min
    (div_pos hO.weight.1 (one_pos.trans_le hO.one_le_K)) hO.weight.1))⟩

end InputTolerances
end Curvature.NormalRecord
