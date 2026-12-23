import Curvature.LowReference.NormalLabels.Curvature
import Curvature.LowReference.NormalLabels.Waves
import Curvature.LowReference.Prefix.Faces

/-!
# Optical estimates and both signed charts on the normalized product

Lemma `st:fd180-5:labels`. Take the choices of `st:fd180-5:choices` and any normal record N at
these parameters with `max(η,β) ≤ δ_pre`. The structure `LabelConclusions` collects all assertions
about the product of N: the provisional and qualitative data, the three rows, the wave record at
`(K_W m,β,η_*)` with the graph evolutions on every positive cut and the cap spaces on singletons,
comparison two on both transported charts and on the slice charts of both signs, the angular
estimate `128C_ray η ≤ 1/128`, and the bounds of the curvature on every leaf and on every full face.
-/

open MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ENNReal ContDiff Manifold
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.NormalRecord.PrefixParameters.Admissible

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold
attribute [local instance] Time.Domain.charts Time.Domain.manifold

open Angular (Space Sphere)
open Coarea (slope sliceGradient)
open Dispersive (angularD)
open Initial.Annulus (Parameters)
open Optical (PhaseSpace)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (AngularBasis roundLabel)
open ProductSlab (CommonChart Window chartConstant chartWeight)
open Strategy.NormalGraph (prefixConstant)
open Strategy.PrefixWaves (CapNorms CutWaves)
open Strategy.Provisional

local notation "A₄" => 𝓡∂ 4

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {V : PrefixParameters p} (h : V.Admissible.{u}) {ε : ℝ} (N : Record.{u} V.multipliers ε)
    (hδ : max N.q.η N.q.β ≤ V.δpre)

/-- The assertions of `st:fd180-5:labels` for the normal record N. The slab is `N.datum.R.S`, its
product in the labels is `N.datum.framed`, and `N.phases` are the two phases in the labels. -/
structure LabelConclusions : Prop where
  /-- The provisional data of `st:fd152-2:inputs` hold with the metric, the frame and the phases of
  the record and with its sizes. -/
  provisional : (h.provisional N hδ).toGeometry = N.datum.geometry ∧
    (N.q.sizes N.unit).m = N.q.m ∧ (N.q.sizes N.unit).η = N.q.η ∧ (N.q.sizes N.unit).β = N.q.β
  /-- The phases in the labels are the pullbacks of the phases of the slab. -/
  phases : ∀ (σ : Sign) (z : ℝ × Space) (θ : Sphere), N.phases.u σ (z.1,z.2,θ) =
    N.datum.R.phases.u σ (N.datum.R.S.coords N.datum.R.label z,θ)
  /-- The qualitative data of `st:fd152-4:paths` hold for all choices of the round bases. -/
  qualitative : ∀ round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ,
    ∃ (K : ℝ) (R : (h.provisional N hδ).Qualitative (Λ := prefixConstant V.multipliers.d)
      N.datum.compared), R.round = round ∧ PrefixConclusions R K
  /-- `X_i(r) ≤ C_br η` for `i = 1,2,3` and `0 ≤ r ≤ S`. -/
  rows : ∀ i, ∀ r ∈ Icc 0 N.S, runningRow N.datum.geometry.transported i r ≤
    ENNReal.ofReal (V.common.optical.Cbr * N.q.η)
  /-- `C_br η ≤ h/4`. -/
  size : V.common.optical.Cbr * N.q.η ≤ V.common.optical.h / 4
  /-- The dispersion, the alignment, the bounds of the frame Hessian and the fixed-face data of
  `st:fd180-1:wave-record`. -/
  wave : WaveRecord (h.ceilings.wave h.common) N
  /-- The coefficient bound of the wave record is `K_W m` and its graph weight is `η_*`. -/
  numbers : (h.ceilings.wave h.common).K = V.common.optical.K ∧
    (h.ceilings.wave h.common).η = V.common.optical.η ∧
    max (V.common.optical.K * N.q.m) N.q.β ≤ V.common.optical.η
  /-- The evolutions of `st:restart:completed-wave:evolution` on every positive cut, at the graph
  weight `η_*` and with the constant `10⁶K_W²`. -/
  evolutions : (chartWeight V.common.optical.η : ℝ) = V.common.optical.η ∧
    chartConstant V.common.optical.K = 10^6 * V.common.optical.K^2 ∧
    ∀ W : Window N.S, ∃ hc : CommonChart N.datum.geometry.labelled W 2 V.common.optical.K ε
      V.multipliers.M V.common.optical.η, CutWaves hc
  /-- On singletons the cap spaces and the section bound remain and the face norms vanish. -/
  singletons : (∀ t : Icc 0 N.S,
      CapNorms wave.wave.chart.leafMetrics (chartWeight V.common.optical.η) t) ∧
    ∀ t ∈ Icc 0 N.S, ∀ (σ : Sign) (i k : Fin 3) (θ : Sphere) (v : ℝ),
      eLpNorm (fun q => Strichartz.frameH N.uniform.setting (N.phases.joint σ) i k (q,θ)) 2
        ((N.phases.signed σ θ).sectionArea t v) ≤ V.common.optical.CH ∧
      ∀ (f : N.datum.framed.times × Space → ℝ) (z : ℝ≥0∞),
        eLpNorm f z ((N.phases.face σ θ v).restrict {q | q.1.val ∈ Icc t t}) = 0
  /-- `I₃/2 ≤ g ≤ 2I₃` for the full pulled-back slice metric in both transported charts. -/
  transported_charts : ∀ {Λ : ℝ} {hc : Compared (h.provisional N hδ).toFramed Λ}
    (R : (h.provisional N hδ).Qualitative hc) (σ : Sign) (θ : Sphere),
      (R.graphChart σ θ).Comparison 2 ∧ (R.angularChart σ θ).Comparison 2
  /-- For each sign the slice chart `(u_σ,d_ωu_σ)` is a diffeomorphism onto `ℝ ⊕ T*_ω𝕊²` with
  comparison two. -/
  slice_charts : ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 N.S, ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ,
    (∀ x, e x = WithLp.toLp 2
      (N.phases.u σ (t,x,θ),angularD (fun ν => N.phases.u σ (t,x,ν)) θ)) ∧
    ∀ y Y, 2⁻¹ * ‖Y‖^2 ≤
        N.datum.framed.g (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ∧
      N.datum.framed.g (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ≤ 2 * ‖Y‖^2
  /-- `|b_σ-1| + |d_ωb_σ| + ‖G_σ-g_{𝕊²}‖ ≤ 128C_ray η` with `b_σ = |∇u_σ|⁻¹`, `N_σ = b_σ∇u_σ` and
  `G_σ = g_t(d_ωN_σ,d_ωN_σ)`. -/
  angular : ∀ (σ : Sign) (z : ℝ × Space), z.1 ∈ Icc 0 N.S → ∀ θ : Sphere,
    |N.phases.nullLapse σ z θ - 1| + ‖angularD (N.phases.nullLapse σ z) θ‖ +
      ‖N.phases.normalGram σ z θ - innerSL ℝ‖ ≤ 128 * V.common.Cray * N.q.η
  /-- `128C_ray η ≤ 1/128`. -/
  small : 128 * V.common.Cray * N.q.η ≤ 1/128
  /-- The covariant curvature is the one of the observer convention,
  `R(x,y,u,v) = g(R♯(x,y)v,u)`. -/
  convention : ∀ (w : N.datum.R.S.M) (x y a b : TangentSpace A₄ w),
    letI := tangent_finite A₄ w
    Bel.value (N.datum.R.S.metric.jetTensor 0 w) x y a b =
      N.datum.R.S.g w a (N.datum.R.S.metric.toSmoothMetric.mixed w x y b)
  /-- `‖R(t)‖₂ ≤ m` at every time, for the length of `h_T = g + 2T♭⊗T♭`. -/
  leaves : ∀ t : N.datum.R.S.J, eLpNorm (fun z : N.datum.R.S.Leaf t =>
    N.datum.R.S.maximal.curvatureLength z.val) 2 (N.datum.R.S.μ t) ≤ ENNReal.ofReal N.q.m
  /-- The generator of the faces of `u_σ` is `Y = T + σN_σ`. -/
  generator : ∀ (σ : Sign) (θ : Sphere) (w : N.datum.R.S.M),
    (N.datum.R.phases.signed σ θ).null.L w = normal A₄ N.datum.R.S.g N.datum.R.S.t w +
      σ.val • ((slope A₄ N.datum.R.S.g N.datum.R.S.t
        (fun q => N.datum.R.phases.u σ (q,θ)) w)⁻¹ •
          sliceGradient A₄ N.datum.R.S.g N.datum.R.S.t (fun q => N.datum.R.phases.u σ (q,θ)) w)
  /-- On every face `u_σ = v` with birth zero the contractions of the curvature with Y in the first
  and in the last slot have the same norm in `L²(n dt dA_t)`, which is at most m. -/
  faces : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
    eLpNorm (fun w => N.datum.R.S.firstLength w ((N.datum.R.phases.signed σ θ).null.L w)) 2
        ((N.datum.R.phases.signed σ θ).face v) =
      eLpNorm (fun w => N.datum.R.S.lastLength w ((N.datum.R.phases.signed σ θ).null.L w)) 2
        ((N.datum.R.phases.signed σ θ).face v) ∧
    eLpNorm (fun w => N.datum.R.S.lastLength w ((N.datum.R.phases.signed σ θ).null.L w)) 2
        ((N.datum.R.phases.signed σ θ).face v) ≤ ENNReal.ofReal N.q.m
  /-- The same bounds for the square sums over the adapted frame in the labels. -/
  labelled : (∀ t ∈ Icc 0 N.S,
      N.datum.framed.leafNorm t 2 N.datum.framed.R ≤ ENNReal.ofReal N.q.m) ∧
    ∀ (σ : Sign) (θ : Sphere) (v : ℝ), N.phases.flux σ θ v 0 ≤ ENNReal.ofReal N.q.m

/-- **Lemma** `st:fd180-5:labels`. At the choices of `st:fd180-5:choices` every normal record with
`max(η,β) ≤ δ_pre` has all the asserted properties. -/
theorem label_conclusions : h.LabelConclusions N hδ where
  provisional := h.provisional_geometry N hδ
  phases _ _ _ := rfl
  qualitative := h.qualitative N hδ
  rows := (h.optical_conclusions N hδ).rows
  size := (h.optical_conclusions N hδ).size
  wave := h.wave_record N hδ
  numbers := ⟨rfl,rfl,(h.wave_record N hδ).weight⟩
  evolutions := ⟨(h.wave_record N hδ).chart.1,(h.wave_record N hδ).chart.2.1,
    (h.optical_conclusions N hδ).cuts⟩
  singletons := ⟨(h.optical_conclusions N hδ).caps,fun _ ht σ i k θ v =>
    (h.wave_record N hδ).singleton_traces ht σ i k θ v⟩
  transported_charts R σ θ := by
    obtain ⟨-,-,-,hR⟩ := h.face_records N hδ R
    exact ⟨(hR σ θ).1,(hR σ θ).2.1⟩
  slice_charts σ θ _ ht := by
    obtain ⟨e,he,h₂,-⟩ := h.slice_chart N hδ σ θ ht
    exact ⟨e,he,h₂⟩
  angular σ _ hz θ := h.angular_defect N hδ σ hz θ
  small := h.ray_le N hδ
  convention := N.datum.R.S.observer_value
  leaves := N.datum.slab_curvature
  generator σ θ w := by
    refine ((N.datum.R.phases.signed σ θ).null_L w).trans ?_
    rw [smul_smul,div_eq_mul_inv]
  faces := N.datum.face_curvature
  labelled := ⟨fun _ ht => N.datum.leaf_curvature ht,fun σ θ v =>
    N.datum.bounds.b2 σ θ v 0 ⟨le_rfl,N.length.1⟩⟩

end Curvature.NormalRecord.PrefixParameters.Admissible
