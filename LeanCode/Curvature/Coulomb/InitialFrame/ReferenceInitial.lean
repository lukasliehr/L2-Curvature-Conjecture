import Curvature.Coulomb.InitialFrame.InitialPotential
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Initial connection and potential in the reference gauge

Proposition `st:preliminaries:reference-initial:bounds`. There are absolute `d₀ > 0` and `C > 0`
with the following property. In a vacuum normal chart let `n(0,x) → 1`, let `g(0), g(0)⁻¹` be
bounded with all derivatives and `Dg(0)` in every `H^m`, and let
`d_in = ‖g(0) - I‖_{H²_{-1/2}} + ‖k(0)‖_{H¹_{-3/2}} ≤ d₀`. Take a smooth adapted Coulomb frame with
`e(0) = f₀` and a smooth array B with the compact test equations of the curl potential. Let
`A₀, B, TB` at zero lie in `L⁶(dx)` with gradients in `L²(dx)`. Then `B, TB` lie in `L⁶(dμ_{g(0)})`
and the leaf norms at zero satisfy
`‖𝐑‖₂ + ‖A‖₂ + ‖dA‖₂ + ‖TA‖₂ + ‖A₀‖₄ + ‖dA₀‖₂ + ‖dA₀‖₃ + ‖ddA₀‖_{3/2} + ‖dB‖₂ + ‖ddB‖₂ + ‖dTB‖₂
≤ C d_in`. The memberships of `g(0) - I` and `k(0)` in the weighted spaces of higher order are not
needed.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.InitialFrame

open Bel (ChartSmooth)
open Connection (Setting)
open Connection.Temporal (VacuumChart SlabFrame mul_ofReal add_ofReal ofNat_ofReal chartCost
  chartCost_pos)
open Connection.Temporal.VacuumChart (setting CurlTests potential_array)
open Canonical (AllBounded AllSobolev)
open CoordinateDensity (matrix)
open Elliptic.ReferenceChart (Pair Entries leafNorm leafMeasure)
open Elliptic.ScalarChart (Metric)
open Elliptic.ScalarChart.Inverse (Small C₀ C₀_pos κ₀ κ₀_pos)
open Harmonic (X)
open Initial (leafGram leafSecond startTime initialInput temporalOutput frameCurvature)
open Initial.TemporalBound (frameMatrix SmoothArray smooth_spatial curvEntries)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval (incl)
open Sobolev (classicalGradient)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "I" => 𝓘(ℝ, X)

/-! ### The small chart condition -/

/-- `‖g⁻¹ - I‖_∞ + ‖b‖₃ ≤ (2 + C_g) a` if `‖g - I‖_∞ ≤ a` and `‖Dg‖₃ ≤ a`. -/
theorem small_chart {g : X → Mat₃} (hg : Metric g) {a : ℝ} (ha : 0 ≤ a)
    (h₁ : ⨆ x, ‖g x - 1‖ₑ ≤ ENNReal.ofReal a)
    (h₂ : eLpNorm (classicalGradient g) 3 volume ≤ ENNReal.ofReal a)
    (h : (2 + chartCost) * a ≤ κ₀) : Small g := by
  have hc := chartCost_pos.le
  have H := (Elliptic.ScalarChart.comparison.{0}).choose_spec.2 g hg
  have b₁ : eLpNorm (fun x => (g x)⁻¹ - 1) ⊤ volume ≤ ENNReal.ofReal (2 * a) := by
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun x => ?_)
    have h₃ : ‖g x - 1‖ ≤ a := by
      have := (le_iSup (fun x => ‖g x - 1‖ₑ) x).trans h₁
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff ha] at this
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((H.inverse x).trans (by linarith))
  have b₂ : eLpNorm (Elliptic.ScalarChart.b g) 3 volume ≤ ENNReal.ofReal (chartCost * a) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := classicalGradient g) (c := chartCost)
      (.of_forall fun x => ?_) 3).trans (mul_ofReal hc le_rfl h₂)
    refine le_trans ?_ (H.coefficients x)
    exact le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine (add_ofReal (by positivity) (by positivity) b₁ b₂).trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

/-! ### The statement -/

/-- The eleven leaf norms on the initial leaf. -/
def initialOutput {V : VacuumChart} {E : Fin 3 → Event → X} (h : SlabFrame V.space E)
    (B : Event → Entries (Fin 3)) : ℝ≥0∞ :=
  let g := leafGram V.space 0
  let r := startTime V
  let C := setting h
  leafNorm g 2 (fun x : X => curvEntries C (r,x)) +
  leafNorm g 2 (fun x : X => C.spatialEntries (r,x)) +
  leafNorm g 2 (fun x : X => C.derivArray C.spatialEntries (r,x)) +
  leafNorm g 2 (fun x : X => C.timeArray C.spatialEntries (r,x)) +
  leafNorm g 4 (fun x : X => C.temporalEntries (r,x)) +
  leafNorm g 2 (fun x : X => C.derivArray C.temporalEntries (r,x)) +
  leafNorm g 3 (fun x : X => C.derivArray C.temporalEntries (r,x)) +
  leafNorm g (3/2) (fun x : X => C.derivArray (C.derivArray C.temporalEntries) (r,x)) +
  leafNorm g 2 (fun x : X => C.derivArray (B ∘ incl) (r,x)) +
  leafNorm g 2 (fun x : X => C.derivArray (C.derivArray (B ∘ incl)) (r,x)) +
  leafNorm g 2 (fun x : X => C.derivArray (C.timeArray (B ∘ incl)) (r,x))

section Data

variable {V : VacuumChart} {E : Fin 3 → Event → X} (h : SlabFrame V.space E)

theorem curvature_initial (x : X) : curvEntries (setting h) (startTime V,x) =
    frameCurvature V.space (0,x) fun i => E i (0,x) :=
  (Initial.frameCurvature_eq h (startTime V,x)).symm

theorem chart_quadratic (x v : X) :
    v.ofLp ⬝ᵥ leafGram V.space 0 x *ᵥ v.ofLp = V.space.h (0,x) v v := by
  have h₂ := CoordinateDensity.quadratic (chartMetric V) x v
  rwa [chart_matrix V] at h₂

/-- The seven terms of the input of the initial connection lemma. -/
theorem input_bound (hE : ∀ i x, E i (0,x) = initialFrame (chartMetric V) i x)
    (hg : Metric (leafGram V.space 0)) {a : ℝ} (ha : 0 ≤ a)
    (hR : leafNorm (leafGram V.space 0) 2
      (fun x => frameCurvature V.space (0,x) fun i => E i (0,x)) ≤ ENNReal.ofReal a)
    (hD : ⨆ p ∈ Icc (2:ℝ≥0∞) 6, (eLpNorm (classicalGradient (leafGram V.space 0)) p volume +
      eLpNorm (leafSecond V.space 0) p volume) ≤ ENNReal.ofReal a)
    (hA : normOne (connectionArray (chart_riemannian V) (chartSecond V)) ≤ ENNReal.ofReal a)
    (hS : ⨆ p ∈ Icc (2:ℝ≥0∞) 6, (eLpNorm (classicalGradient fun x => frameArray fun j =>
        initialFrame (chartMetric V) j x) p volume +
      eLpNorm (connectionArray (chart_riemannian V) (chartSecond V)) p volume) ≤
        ENNReal.ofReal a) :
    initialInput h ≤ ENNReal.ofReal (8 * a) ∧
    (∀ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm (fun x : X => (setting h).spatialEntries (startTime V,x)) p
      volume ≤ ENNReal.ofReal a) ∧
    eLpNorm (fun x : X => (setting h).derivArray (setting h).spatialEntries (startTime V,x)) 2
      volume ≤ ENNReal.ofReal (2 * a) ∧
    eLpNorm (classicalGradient (frameMatrix E 0)) 3 volume ≤ ENNReal.ofReal a := by
  have m₂ : (2:ℝ≥0∞) ∈ Icc (2:ℝ≥0∞) 6 := ⟨le_rfl, by norm_num⟩
  have m₃ : (3:ℝ≥0∞) ∈ Icc (2:ℝ≥0∞) 6 := ⟨by norm_num, by norm_num⟩
  have m₆ : (6:ℝ≥0∞) ∈ Icc (2:ℝ≥0∞) 6 := ⟨by norm_num, le_rfl⟩
  have hD' (p : ℝ≥0∞) (hp : p ∈ Icc (2:ℝ≥0∞) 6) := (le_iSup₂ (f := fun (p : ℝ≥0∞)
    (_ : p ∈ Icc (2:ℝ≥0∞) 6) => eLpNorm (classicalGradient (leafGram V.space 0)) p volume +
      eLpNorm (leafSecond V.space 0) p volume) p hp).trans hD
  have hS' (p : ℝ≥0∞) (hp : p ∈ Icc (2:ℝ≥0∞) 6) := (le_iSup₂ (f := fun (p : ℝ≥0∞)
    (_ : p ∈ Icc (2:ℝ≥0∞) 6) => eLpNorm (classicalGradient fun x => frameArray fun j =>
      initialFrame (chartMetric V) j x) p volume +
        eLpNorm (connectionArray (chart_riemannian V) (chartSecond V)) p volume) p hp).trans hS
  have he : (fun x : X => (setting h).spatialEntries (startTime V,x)) =
      connectionArray (chart_riemannian V) (chartSecond V) :=
    funext fun x => spatial_initial h x hE
  have a₁ (p : ℝ≥0∞) (hp : p ∈ Icc (2:ℝ≥0∞) 6) : eLpNorm (fun x : X =>
      (setting h).spatialEntries (startTime V,x)) p volume ≤ ENNReal.ofReal a := by
    rw [he]
    exact le_add_self.trans (hS' p hp)
  have a₂ : eLpNorm (classicalGradient (frameMatrix E 0)) 3 volume ≤ ENNReal.ofReal a := by
    rw [frame_initial hE]
    exact le_self_add.trans (hS' 3 m₃)
  have a₃ : eLpNorm (fun x : X => (setting h).derivArray (setting h).spatialEntries
      (startTime V,x)) 2 volume ≤ ENNReal.ofReal (2 * a) := by
    refine (array_first h (startTime V) hg (F := (setting h).spatialEntries)
      (f := fun k => (h.chart V.maximal).entry k.1.succ k.2.val.1 k.2.val.2)
      (fun k => funext fun q => (h.chart V.maximal).entry_eq k.1.succ k.2.val.1 k.2.val.2 q)
      (fun k => (h.chart V.maximal).entry_smooth k.1.succ k.2.val.1 k.2.val.2) 2).trans
        (mul_ofReal two_pos.le (ofNat_ofReal 2) ?_)
    rw [he]
    rw [normOne, Canonical.order_one] at hA
    exact le_add_self.trans hA
  refine ⟨?_, a₁, a₃, a₂⟩
  have a₄ : leafNorm (leafGram V.space 0) 2 (fun x : X => curvEntries (setting h)
      (startTime V,x)) ≤ ENNReal.ofReal a := by
    rwa [show (fun x : X => curvEntries (setting h) (startTime V,x)) =
      fun x => frameCurvature V.space (0,x) fun i => E i (0,x) from
        funext (curvature_initial h)]
  refine (add_ofReal (by positivity) (by positivity) (add_ofReal (by positivity) ha
    (add_ofReal (by positivity) ha (add_ofReal (by positivity) ha (add_ofReal (by positivity) ha
      (add_ofReal ha ha (le_self_add.trans (hD' 3 m₃)) (le_add_self.trans (hD' 2 m₂)))
        (le_add_self.trans (hD' 6 m₆))) a₄) a₂) (iSup₂_le a₁)) a₃).trans_eq ?_
  congr 1
  ring

end Data

/-- The constant of the final sum. -/
def outputTotal (L Cₜ P : ℝ) : ℝ :=
  L + 2 * (chartCost * L) + 8 * (chartCost * (Cₜ * L)) + P + 1296 * (chartCost * (C₀ * L))

/-- **Proposition `st:preliminaries:reference-initial:bounds`.** The constants depend on nothing.
The time derivatives at zero are those of the slab `[0,a_*] × ℝ³`, so they are right derivatives.
Since `d_in ≤ d₀` the bound contains the finiteness of the eleven norms. -/
theorem reference_initial : ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ V : VacuumChart,
    Tendsto (fun x : X => V.space.n (0,x)) (cocompact X) (𝓝 1) →
    chartSize V ≤ ENNReal.ofReal d₀ →
    AllBounded (leafGram V.space 0) → AllBounded (fun x => (leafGram V.space 0 x)⁻¹) →
    AllSobolev (classicalGradient (leafGram V.space 0)) →
    ∀ (E : Fin 3 → Event → X) (h : SlabFrame V.space E), (setting h).Coulomb →
    (∀ i x, E i (0,x) = initialFrame (chartMetric V) i x) →
    MemLp (fun x : X => (setting h).temporalEntries (startTime V,x)) 6 volume →
    MemLp (classicalGradient fun x : X => (setting h).temporalEntries (startTime V,x)) 2 volume →
    ∀ B : Event → Entries (Fin 3), ChartSmooth V.space.slab B → CurlTests h B →
    (∀ k : Fin 3 × Pair, MemLp (fun x : X => B (0,x) k) 6 volume ∧
      MemLp (classicalGradient fun x : X => B (0,x) k) 2 volume ∧
      MemLp (fun x : X => (setting h).timeArray (B ∘ incl) (startTime V,x) k) 6 volume ∧
      MemLp (classicalGradient fun x : X =>
        (setting h).timeArray (B ∘ incl) (startTime V,x) k) 2 volume) →
    MemLp (fun x : X => B (0,x)) 6 (leafMeasure (leafGram V.space 0)) ∧
    MemLp (fun x : X => (setting h).timeArray (B ∘ incl) (startTime V,x)) 6
      (leafMeasure (leafGram V.space 0)) ∧
    initialOutput h B ≤ ENNReal.ofReal C * chartSize V := by
  obtain ⟨C_i, δ_i, hCi, hδi, hi⟩ := initial_chart
  obtain ⟨C_f, hCf, hf⟩ := initial_frame_estimates
  obtain ⟨Cₜ, δₜ, hCt, hδt, ht⟩ := Initial.initial_connection
  obtain ⟨P, hP, hp⟩ := potential_array
  have hc := chartCost_pos
  have hC₀ := C₀_pos
  have hκ := κ₀_pos
  set L : ℝ := C_i * (1 + C_f) with hL
  have hL₁ : 1 ≤ L := by nlinarith
  have hL₀ : 0 < L := by linarith
  have hCt₀ : 0 < Cₜ := by linarith
  set K : ℝ := 1 + 3 * L + 24 * (Cₜ * L) + 648 * (C₀ * L) with hK
  have hK₁ : 1 ≤ K := by
    have : 0 ≤ 3 * L + 24 * (Cₜ * L) + 648 * (C₀ * L) := by positivity
    linarith
  have hPK := hP K hK₁
  have hT : 0 < outputTotal L Cₜ (P K) := by
    unfold outputTotal
    positivity
  refine ⟨min δ_i (min (κ₀ / ((2 + chartCost) * L)) (min (δₜ / (8 * L)) L⁻¹)),
    11 * outputTotal L Cₜ (P K), by positivity, by positivity, ?_⟩
  intro V hn hd hb₁ hb₂ hb₃ E h hC hE m₆ m₂ B hB hBT hm
  set δ : ℝ := (chartSize V).toReal with hδ
  have hfin : chartSize V < ⊤ := hd.trans_lt ENNReal.ofReal_lt_top
  have hs : chartSize V = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hfin.ne).symm
  have h₀ : 0 ≤ δ := ENNReal.toReal_nonneg
  have hle : δ ≤ min δ_i (min (κ₀ / ((2 + chartCost) * L)) (min (δₜ / (8 * L)) L⁻¹)) := by
    rw [hs] at hd
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hd
  have d₁ : chartSize V ≤ ENNReal.ofReal δ_i :=
    hs ▸ ENNReal.ofReal_le_ofReal (hle.trans (min_le_left _ _))
  have d₂ : (2 + chartCost) * (L * δ) ≤ κ₀ := by
    have := (le_div_iff₀ (by positivity)).mp
      (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have d₃ : 8 * (L * δ) ≤ δₜ := by
    have := (le_div_iff₀ (by positivity)).mp
      (hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    linarith
  have d₄ : L * δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left
      (hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hL₀.le
    rwa [mul_inv_cancel₀ hL₀.ne'] at this
  have d₅ : δ ≤ 1 := (le_mul_of_one_le_left h₀ hL₁).trans d₄
  have ha : 0 ≤ L * δ := by positivity
  -- the initial chart
  obtain ⟨⟨hdat, hη⟩, hg, hall⟩ := hi V d₁
  have hz : ((0:ℝ),(0:X)) ∈ V.space.slab := V.mem (startTime V).property 0
  have hall := hall (fun x i => E i (0,x)) fun x i j =>
    h.orthonormal (0,x) (V.mem (startTime V).property x) i j
  have hiL : ENNReal.ofReal C_i * chartSize V ≤ ENNReal.ofReal (L * δ) := by
    rw [hs, ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by nlinarith) h₀)
  have q₇ := (le_add_self).trans hall
  have hall₆ := (le_self_add).trans hall
  have q₆ := ((le_add_self).trans hall₆).trans hiL
  have hall₅ := (le_self_add).trans hall₆
  have hall₄ := (le_self_add).trans hall₅
  have q₄ := ((le_add_self).trans hall₄).trans hiL
  have q₁ := ((le_self_add.trans (le_self_add.trans le_self_add)).trans hall₄).trans hiL
  -- the initial frame
  have hdatum : SmallDatum (chartMetric V) (chartSecond V) :=
    { datum := hdat
      small := hη
      bounded := by rwa [chart_matrix V]
      inverse := by rwa [chart_matrix V]
      sobolev := by rwa [chart_matrix V] }
  have hfr := (hf (chartMetric V) (chartSecond V) hdatum).2.2.1
  have hfL : ENNReal.ofReal C_f * eta (chartMetric V) (chartSecond V) ≤ ENNReal.ofReal (L * δ) := by
    refine (mul_le_mul_right q₇ _).trans ?_
    rw [hs, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hCf.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hL, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) h₀
  have f₁ : normOne (connectionArray (chart_riemannian V) (chartSecond V)) ≤
      ENNReal.ofReal (L * δ) := ((le_add_self.trans le_self_add).trans hfr).trans hfL
  have f₂ : ⨆ p ∈ Icc (2:ℝ≥0∞) 6, (eLpNorm (classicalGradient fun x => frameArray fun j =>
        initialFrame (chartMetric V) j x) p volume +
      eLpNorm (connectionArray (chart_riemannian V) (chartSecond V)) p volume) ≤
        ENNReal.ofReal (L * δ) := by
    refine (iSup₂_mono fun p _ => ?_).trans ((le_add_self.trans hfr).trans hfL)
    exact add_le_add le_self_add le_rfl
  obtain ⟨i₁, i₂, i₃, i₄⟩ := input_bound h hE hg ha q₄ q₆ f₁ f₂
  -- smallness and the initial connection
  have hsm : Small (leafGram V.space 0) := small_chart hg ha q₁ (le_self_add.trans
    ((le_iSup₂ (f := fun (p : ℝ≥0∞) (_ : p ∈ Icc (2:ℝ≥0∞) 6) =>
      eLpNorm (classicalGradient (leafGram V.space 0)) p volume +
        eLpNorm (leafSecond V.space 0) p volume) 3 ⟨by norm_num, by norm_num⟩).trans q₆)) d₂
  obtain ⟨hh, ho⟩ := ht V E h hC hn hg hsm m₆ m₂ (8 * (L * δ)) ⟨by positivity, d₃⟩ i₁
  -- the potential
  obtain ⟨p₁, p₂⟩ := potential_derivatives h (startTime V) hg hsm hB hBT
    (fun k => ⟨(hm k).1, (hm k).2.1⟩) (b := 2 * (L * δ)) (c := L * δ) (by positivity) ha i₃ i₄
  have o₈ := (le_add_self).trans ho
  have ho₇ := (le_self_add).trans ho
  have o₇ := (le_add_self).trans ho₇
  have ho₆ := (le_self_add).trans ho₇
  have o₆ := (le_add_self).trans ho₆
  have ho₅ := (le_self_add).trans ho₆
  have o₅ := (le_add_self).trans ho₅
  have ho₄ := (le_self_add).trans ho₅
  have o₄ := (le_add_self).trans ho₄
  have ho₃ := (le_self_add).trans ho₄
  have ho₂ := (le_self_add).trans ho₃
  have n₃ : 0 ≤ Cₜ * (8 * (L * δ)) := by positivity
  have hin : eLpNorm (fun x : X => (setting h).spatialEntries (startTime V,x)) 2 volume +
      eLpNorm (fun x : X => (setting h).spatialEntries (startTime V,x)) 3 volume +
      eLpNorm (fun x : X => (setting h).spatialEntries (startTime V,x)) 6 volume +
      eLpNorm (classicalGradient fun x : X => V.space.n (startTime V,x)) 3 volume +
      eLpNorm (fun x : X => (setting h).temporalEntries (startTime V,x)) 6 volume +
      eLpNorm (fun x : X => (setting h).timeArray (setting h).spatialEntries (startTime V,x)) 2
        volume +
      eLpNorm (fun x : X => (setting h).derivArray (B ∘ incl) (startTime V,x)) 6 volume ≤
        ENNReal.ofReal (K * δ) := by
    refine (add_ofReal (by positivity) (by positivity) (add_ofReal (by positivity) n₃
      (add_ofReal (by positivity) n₃ (add_ofReal (by positivity) n₃ (add_ofReal (by positivity) ha
        (add_ofReal ha ha (i₂ 2 ⟨le_rfl, by norm_num⟩) (i₂ 3 ⟨by norm_num, by norm_num⟩))
          (i₂ 6 ⟨by norm_num, le_rfl⟩)) (le_self_add.trans ho₂)) (le_add_self.trans ho₂)) o₅)
            p₁).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hK]
    linarith
  have hpot := hp V E h hC B hB hBT K δ (startTime V) hK₁ h₀ d₅ (fun x v => by
    have := hg.bounds x v
    rwa [chart_quadratic] at this) hh hm hin
  have w₁ := ((le_add_self.trans (le_self_add.trans le_self_add)).trans hpot)
  have w₂ := ((le_add_self.trans le_self_add).trans hpot)
  -- the sum of the leaf norms
  have H := (Elliptic.ScalarChart.comparison.{0}).choose_spec.2 _ hg
  have harr {ι : Type} [Fintype ι] (F : X → EuclideanSpace ℝ ι) {p : ℝ≥0∞} (hp : 1 ≤ p) {b : ℝ}
      (hb : eLpNorm F p volume ≤ ENNReal.ofReal b) :
      leafNorm (leafGram V.space 0) p F ≤ ENNReal.ofReal (chartCost * b) :=
    (H.arrays _ F p hp).1.trans (mul_ofReal hc.le le_rfl hb)
  have h₃₂ : (1:ℝ≥0∞) ≤ 3/2 :=
    (ENNReal.toReal_le_toReal (by simp) (by finiteness)).mp (by norm_num)
  set T := outputTotal L Cₜ (P K) with hTdef
  have hTδ : T * δ = L * δ + 2 * (chartCost * (L * δ)) + 8 * (chartCost * (Cₜ * (L * δ))) +
      P K * δ + 1296 * (chartCost * (C₀ * (L * δ))) := by
    rw [hTdef, outputTotal]
    ring
  have s₁ : 0 ≤ chartCost * (L * δ) := by positivity
  have s₂ : 0 ≤ chartCost * (Cₜ * (L * δ)) := by positivity
  have s₃ : 0 ≤ P K * δ := by positivity
  have s₄ : 0 ≤ chartCost * (C₀ * (L * δ)) := by positivity
  have hTn : 0 ≤ T * δ := by positivity
  have hT₂ {q : ℝ≥0∞} {b : ℝ} (hq : q ≤ ENNReal.ofReal b) (hb : b ≤ T * δ) :
      q ≤ ENNReal.ofReal (T * δ) := hq.trans (ENNReal.ofReal_le_ofReal hb)
  have t₁ : leafNorm (leafGram V.space 0) 2 (fun x : X => curvEntries (setting h)
      (startTime V,x)) ≤ ENNReal.ofReal (T * δ) := by
    rw [show (fun x : X => curvEntries (setting h) (startTime V,x)) =
      fun x => frameCurvature V.space (0,x) fun i => E i (0,x) from funext (curvature_initial h)]
    exact hT₂ q₄ (by linarith)
  have t₂ := hT₂ (harr _ one_le_two (i₂ 2 ⟨le_rfl, by norm_num⟩)) (by linarith)
  have t₃ := hT₂ (harr _ one_le_two i₃) (by linarith)
  have t₄ := hT₂ (harr _ one_le_two o₅) (by linarith)
  have t₅ := hT₂ (harr _ (by norm_num) o₆) (by linarith)
  have t₆ := hT₂ (harr _ one_le_two o₄) (by linarith)
  have t₇ := hT₂ (harr _ (by norm_num) o₇) (by linarith)
  have t₈ := hT₂ (harr _ h₃₂ o₈) (by linarith)
  have t₉ := hT₂ w₁ (by linarith)
  have t₁₀ := hT₂ (harr _ one_le_two p₂) (by
    have : chartCost * (324 * ((1 + L * δ) * (C₀ * (2 * (L * δ))))) =
      648 * ((1 + L * δ) * (chartCost * (C₀ * (L * δ)))) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right (add_le_add_right d₄ 1) s₄
    linarith)
  have t₁₁ := hT₂ w₂ (by linarith)
  refine ⟨(H.arrays _ _ 6 (by norm_num)).2.2.mpr (MemLp.of_eval_piLp fun k => (hm k).1),
    (H.arrays _ _ 6 (by norm_num)).2.2.mpr (MemLp.of_eval_piLp fun k => (hm k).2.2.1), ?_⟩
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add t₁ t₂) t₃) t₄) t₅) t₆) t₇) t₈) t₉) t₁₀) t₁₁
  refine hsum.trans_eq ?_
  rw [hs, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
    ENNReal.ofReal_mul (show (0:ℝ) ≤ 11 by norm_num), ENNReal.ofReal_ofNat]
  ring

end Curvature.Coulomb.InitialFrame
