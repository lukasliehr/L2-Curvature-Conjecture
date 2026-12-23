import Curvature.Strategy.PrefixAlignment.Turn
import Curvature.Strategy.PrefixWaves.BandEstimates
import Curvature.Strategy.PrefixWaves.Exterior
import Curvature.Strategy.PrefixWaves.Optics
import Curvature.Strategy.PrefixWaves.Rows
import Curvature.Strategy.PrefixWaves.WaveOutputs
import Curvature.Strategy.Provisional.Bootstrap

/-!
# Optical and wave inputs on the selected provisional prefix: the statement

Theorem `st:a28-optical-prefix:main`. `OpticalConstants` holds the constants, which precede the
datum. `PrefixOutputs` are the optical conclusions on one prefix of positive length for given
transported labels, `InputOutputs` all conclusions for one version of the provisional inputs, and
`SelectedOutputs` those for a selected datum. `OpticalConstants.Guarantee` is the property of the
constants at the preparation P and the low constant `K₀`. It covers all selected data with
`d_* ≤ d₀` and `max(η,β) ≤ η₀`, for all numbers `C_I`, `C_prep`, `C₀`, M and ε.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.PrefixWaves

open Angular (Sphere)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (prefixConstant)
open Optical.Alignment (Background FaceSetting)
open Optical.Bootstrap.SharpEstimate (Full)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (AngularBasis)
open ProductSlab (η₀)
open Provisional
open Strichartz.FixedFace (BandPartition bandConstant)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The constants of `st:a28-optical-prefix:main`. In the notation of the text `d₀` is
`record.distortion`, `h₀` is `bootstrap.size`, `η₀` is `threshold`, `C_br` is `bootstrap.broad`,
`K_W` is `wave` and `C_opt` is `linear`. The graph weight is `η_* = (40K_W·10⁴K_W²)⁻¹`. The other
entries are the constants of the charts, of the lapse, of the parallel frame and of the sharp
estimates, on which the estimates on the prefixes depend. -/
structure OpticalConstants where
  /-- The constants of the face records, among them `d₀`, `C_br` and the comparison of the two
  charts. -/
  record : RecordConstants
  /-- The constants of the broad rows at `d₀`, among them `h₀` and `C_br ≥ C_s ≥ K_f ≥ 1`. -/
  bootstrap : BootstrapConstants record.distortion
  /-- The number h of the continuation bounds. -/
  h : ℝ
  /-- The bound `η₀` of `max(η,β)`. -/
  threshold : ℝ
  /-- The constant `K_W` of the wave data. -/
  wave : ℝ
  /-- The constant `C_opt` of the linear optical bounds. -/
  linear : ℝ
  /-- The graph constant of the translated cutoffs in the alignment estimates. -/
  patch : ℝ
  /-- The two constants of the conditions on the face traces. -/
  trace₁ : ℝ
  trace₂ : ℝ
  distortion_mem : record.distortion ∈ Ioc (0:ℝ) 1
  h_mem : h ∈ Ioc 0 bootstrap.size
  threshold_mem : threshold ∈ Ioc (0:ℝ) 1
  one_wave : 1 ≤ wave
  one_linear : 1 ≤ linear
  one_patch : 1 ≤ patch
  one_trace₁ : 1 ≤ trace₁
  one_trace₂ : 1 ≤ trace₂
  broad_eq : record.broad = bootstrap.broad
  chart_le : record.chart ≤ record.face

namespace OpticalConstants

variable (w : OpticalConstants)

/-- The graph weight lies in `(0,(40K_W·10⁴K_W²)⁻¹]`. -/
theorem weight_mem : η₀ w.wave ∈ Ioc (0:ℝ) (40 * w.wave * (10 ^ 4 * w.wave ^ 2))⁻¹ :=
  ⟨graphWeight_pos w.one_wave,le_rfl⟩

/-- The sizes of the inputs exist, since `η ≤ η₀ ≤ 1`. -/
theorem size_le_one {q : Selected.Numbers} (h : max q.η q.β ≤ w.threshold) : q.η ≤ 1 :=
  ((le_max_left _ _).trans h).trans w.threshold_mem.2

/-- The constant of the five band estimates when the spectral error bounds hold at the number N. It
depends on the constants, the forward constant `C_in = (2π)^{3/2}C_sel` of P and N. -/
def band (P : Choices p) (N : ℝ) : ℝ :=
  bandConstant (Strichartz.FixedFace.waveConstant w.wave) (η₀ w.wave).toNNReal
    (forwardConstant P) N.toNNReal w.linear.toNNReal w.linear.toNNReal

theorem band_pos (P : Choices p) (N : ℝ) : 0 < w.band P N :=
  Strichartz.FixedFace.bandConstant_pos _ _ _ _ _ _

end OpticalConstants

section Prefix

variable {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d : ℝ}
    {z : Sizes}

/-- The optical conclusions of `st:a28-optical-prefix:main` on one prefix of positive length, for a
normal record at `d₀` and transported graph and angular labels R. All linear bounds have the right
side `C_opt η`. -/
structure PrefixOutputs (w : OpticalConstants) (I : Inputs P D hs S d z)
    (N : NormalRecord I w.record.distortion) (R : I.Qualitative N.comparison) : Prop where
  /-- The unique positive parallel graph frame at `K_f`, the hypotheses of `st:a16-sharp:main`, its
  conclusions at `C_s` and the primitives of `nρ`. -/
  broad : PrefixBootstrap w.bootstrap w.h I N R
  /-- The bounds of `st:alignment:broad-frame:bounds` for the deviations, the mixed derivatives and
  the rotation form of the parallel frame. -/
  frames : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
    (broad.frame_inputs.broad σ θ v).uniformSize ≤ ENNReal.ofReal (w.linear * z.η) ∧
      (broad.frame_inputs.broad σ θ v).derivativeSize ≤ ENNReal.ofReal (w.linear * z.η) ∧
        (broad.frame_inputs.broad σ θ v).rotationSize ≤ ENNReal.ofReal (w.linear * z.η)
  /-- The two decompositions and the bounds of `st:a16-sharp:main` in the parallel frame. -/
  sharp : ∀ (σ : Sign) (θ : Sphere) (v : ℝ), Full (broad.sharp_inputs.face w.bootstrap.one_frame
    P.seed.fourier z.η_mem.1 broad.small σ θ v) w.linear
  /-- The sharp bounds and the angular outputs of `st:a16-alignment:actual` on the translated
  patches, with the pointwise isometries, for every planar setting at `K_f` in the graph labels, in
  particular for the one of the parallel frame. -/
  settings : ∀ Q : R.toPrefixLabels.PlanarSettings w.bootstrap.frame,
    I.Sharp (hc := N.comparison) (L := R.toPrefixLabels) Q w.linear ∧
      Background.Outputs (B := I.alignmentBackground N.comparison) (L := R.toLabelCharts)
        (fun σ θ c => FaceSetting.ofPlanar (Q σ θ c)) P.seed.heat w.patch w.linear z.η
  /-- The angular charts of `st:active-optical:ray-chart:quantitative`: the full metric is close to
  the identity, and `|b-1| + |d_ωb| + ‖G - g_{S²}‖` is small at every point. -/
  angular : ∀ (σ : Sign) (θ : Sphere), (R.angularChart σ θ).NearIdentity (w.linear * z.η) ∧
    ∀ y : ℝ × Angular.Space, y.1 ∈ Icc 0 S →
      frameDefect I.transported σ y θ ≤ w.linear * z.η
  /-- The face records on the given labels with the ray and chart estimates, the lapse and energy
  estimates in both charts, the comparisons by two, the charts of `st:short-null:fixed:charts`, all
  first angular estimates and the traces of the frame Hessian. -/
  optics : ∃ F : FaceRecords w.record I, F.labels = R ∧
    PrefixOptics F w.chart_le w.linear w.trace₁ w.trace₂
  /-- (D1)–(D5) at `1/800` and the alignment at `1/2400` on every interval of the prefix. -/
  aligned : AlignedPhases I

/-- All conclusions of `st:a28-optical-prefix:main` for one version of the provisional inputs on
`[0,S]`. -/
structure InputOutputs (w : OpticalConstants) (K₀ : ℝ) (I : Inputs P D hs S d z) : Prop where
  /-- The three running rows with `b₁ = b₃ = h`, `b₂ = h + K₀η` and the bound `C_br η ≤ h/4`. -/
  rows : RowControl I w.h K₀ w.bootstrap.broad
  /-- The transported graph and angular labels with prescribed round bases. On every prefix the same
  charts are labels for a normal record at `d₀`. -/
  labels : ∀ round : (∀ (_ : Sign) (θ : Sphere), AngularBasis θ),
    ∃ (hc : Compared I.toFramed (prefixConstant d)) (K : ℝ) (R : I.Qualitative hc),
      R.round = round ∧ PrefixConclusions R K
  /-- The optical estimates on every prefix of positive length, for all transported labels. -/
  prefixes : ∀ (r : ℝ) (hr : r ∈ Ioc 0 S)
    (N : NormalRecord (I.restrict hr) w.record.distortion)
    (R : (I.restrict hr).Qualitative N.comparison), PrefixOutputs w (I.restrict hr) N R
  /-- The fixed-face wave data, the wave estimates on every cut of positive length, the cap spaces
  at every time and the first completed evolution of the annular waves. -/
  waves : WaveOutputs I w.wave
  /-- The five band estimates for both signs, all bands, all spectral inputs and all measurable sets
  of times with one constant, if the two spectral error bounds hold at `K_err η`. -/
  bands : ∀ Kerr : ℝ, 0 ≤ Kerr →
    (∀ σ : Sign, ErrorBounds I σ (ENNReal.ofReal (Kerr * z.η))) →
      ∀ ψ : ℝ → ℝ, BandPartition ψ → ∀ {Λ : ℝ} (hc : Compared I.toFramed Λ) (σ : Sign),
        BandEstimates I hc σ (w.band P (Kerr * z.η)) ψ

end Prefix

section Selected

variable {P : Choices p} {q : Selected.Numbers}

/-- All conclusions of `st:a28-optical-prefix:main` for one selected datum. The provisional inputs
on its product exist, and the conclusions hold for every version of them. -/
structure SelectedOutputs (w : OpticalConstants) (K₀ : ℝ) (Y : Selected.Datum.{u} P q)
    (hη : q.η ≤ 1) : Prop where
  /-- The frame in normal labels, the exterior data at `Λ = 2e^{2d_*}`, the two paths of the lapse,
  the normal graph theorem, the chain of the sizes and the agreement on common prefixes. -/
  exterior : ExteriorOutputs Y
  inputs : ∃ I : Inputs P Y.input Y.threshold Y.S q.d (q.sizes hη), I.toGeometry = Y.geometry
  outputs : ∀ I : Inputs P Y.input Y.threshold Y.S q.d (q.sizes hη),
    I.toGeometry = Y.geometry → InputOutputs w K₀ I

/-- The property of the constants in `st:a28-optical-prefix:main`, at the preparation P and the low
constant `K₀`. The heat profiles are those of P. The constants precede the numbers
`(C_I,C_prep,C₀,M,ε,d_*)`, the sign, the interval and the datum. -/
structure OpticalConstants.Guarantee (w : OpticalConstants) (P : Choices p) (K₀ : ℝ) : Prop where
  profiles : w.record.profiles = P.seed.heat
  selected : ∀ {q : Selected.Numbers} (Y : Selected.Datum.{u} P q), q.d ≤ w.record.distortion →
    ∀ h : max q.η q.β ≤ w.threshold, SelectedOutputs w K₀ Y (w.size_le_one h)

end Selected

end Curvature.Strategy.PrefixWaves
