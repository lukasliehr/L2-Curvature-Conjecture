import Curvature.LowReference.TimeWindow.CurvatureTrace
import Curvature.Optical.SignedPhase.Areas

/-!
# The increment of the curvature flux in the end time

For `st:a33-reference-window:fixed-caps`. The quantity `Φ₂(s)` is the supremum of the flux norms of
`R·ℓ` on the levels of the signed family cut to `{r ≤ t ≤ s}`, for all birth times in `[0,S)`. It
vanishes at `s = 0`, and its square increases on `[q,s]` by at most `2C³(s-q)` times the square of
the supremum of `‖R(t)‖_{H¹(Σ_t)}` on `[q,s]`. For `s > 0` it is the bootstrap quantity (B2) of the
fixed-phase convention on the prefix.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

open Angular (Sphere)
open DivCurl (arrayNorm)
open Harmonic (X)
open Strategy (Slab Phases Sign)

universe u

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

variable {S : Slab.{u}}

section Face

variable {σ : ℝ} {w : S.M → ℝ} (h : S.Signed σ w)

theorem time_measurable {I : Set ℝ} (hI : MeasurableSet I) : MeasurableSet {p | S.t p ∈ I} :=
  S.maximal.clock_smooth.continuous.measurable hI

/-- The integral over the part of a level at times in I is the time integral of the integrals over
its sections with the lapse. -/
theorem face_times {F : S.M → ℝ≥0∞} (hF : Measurable F) (v : ℝ) {I : Set ℝ}
    (hI : MeasurableSet I) : ∫⁻ p in {p | S.t p ∈ I}, F p ∂h.face v =
      ∫⁻ u in I ∩ S.J.carrier, ∫⁻ p, F p * ENNReal.ofReal (S.n p) ∂h.sectionArea u v := by
  have hm := time_measurable (S := S) hI
  let G : ℝ → ℝ≥0∞ := fun u => ∫⁻ p, F p * ENNReal.ofReal (S.n p) ∂h.sectionArea u v
  have hG (u : ℝ) : ∫⁻ p, {p | S.t p ∈ I}.indicator F p * ENNReal.ofReal (S.n p)
      ∂h.sectionArea u v = I.indicator G u := by
    by_cases hu : u ∈ I
    · rw [indicator_of_mem hu]
      refine lintegral_congr_ae ((h.sectionArea_time u).mono fun p hp => ?_)
      have hq : p ∈ {p | S.t p ∈ I} := by rwa [mem_setOf_eq,hp]
      change _ * _ = _ * _
      rw [indicator_of_mem hq]
    · rw [indicator_of_notMem hu]
      refine (lintegral_congr_ae ((h.sectionArea_time u).mono fun p hp => ?_)).trans lintegral_zero
      have hq : p ∉ {p | S.t p ∈ I} := by rwa [mem_setOf_eq,hp]
      change _ * _ = _
      rw [indicator_of_notMem hq,zero_mul]
  rw [← lintegral_indicator hm,h.lintegral_face v (hF.indicator hm)]
  refine (lintegral_congr hG).trans ?_
  rw [lintegral_indicator hI,Measure.restrict_restrict hI]

/-- The contraction of the curvature with the generator is continuous up to the caps. -/
theorem contraction_continuous : Continuous fun p => arrayNorm (S.RL p (h.null.L p)) := by
  have hc (a : Fin 4 × Fin 4 × Fin 4) : Continuous fun p => S.RL p (h.null.L p) a :=
    (Coarea.scalar_contMDiff (Coulomb.four_smooth S.metric.toSmoothMetric S.setting.atlas
      (S.smooth a.1) (S.smooth a.2.1) (S.smooth a.2.2) h.null.smooth_L)).continuous
  exact (continuous_finsetSum _ fun a _ => (hc a).pow 2).sqrt

end Face

/-- `Φ₂(s)`: the largest norm of `R·ℓ` in `L²(n dt dA)` on the levels of the phases cut to
`{r ≤ t ≤ s}`, for the birth times `r ∈ [0,S)`. -/
def flux (P : Phases S) (s : ℝ) : ℝ≥0∞ :=
  ⨆ (σ : Sign) (θ : Sphere) (v : ℝ) (r ∈ Ico 0 S.τ),
    eLpNorm (fun p => arrayNorm (S.RL p ((P.signed σ θ).null.L p))) 2
      (((P.signed σ θ).face v).restrict {p | S.t p ∈ Icc r s})

/-- The supremum of `‖R(t)‖_{H¹(Σ_t)}` over `[q,s]`. -/
def curvatureSup (S : Slab.{u}) (q s : ℝ) : ℝ≥0∞ :=
  ⨆ (t : S.J) (_ : (t:ℝ) ∈ Icc q s), curvatureNorm S t

theorem curvatureSup_mono {q s q' s' : ℝ} (h : Icc q s ⊆ Icc q' s') :
    curvatureSup S q s ≤ curvatureSup S q' s' :=
  iSup_mono fun _ => iSup_mono' fun ht => ⟨h ht,le_rfl⟩

theorem root_le {x y : ℝ≥0∞} : x ≤ y ^ (1/2 : ℝ) ↔ x ^ 2 ≤ y := by
  rw [one_div,ENNReal.le_rpow_inv_iff zero_lt_two,ENNReal.rpow_two]

theorem flux_le {P : Phases S} {s : ℝ} {b : ℝ≥0∞} : flux P s ≤ b ↔
    ∀ (σ : Sign) (θ : Sphere) (v : ℝ), ∀ r ∈ Ico 0 S.τ,
      eLpNorm (fun p => arrayNorm (S.RL p ((P.signed σ θ).null.L p))) 2
        (((P.signed σ θ).face v).restrict {p | S.t p ∈ Icc r s}) ≤ b := by
  simp only [flux,iSup_le_iff]

theorem flux_term (P : Phases S) (s : ℝ) (σ : Sign) (θ : Sphere) (v : ℝ) {r : ℝ}
    (hr : r ∈ Ico 0 S.τ) : eLpNorm (fun p => arrayNorm (S.RL p ((P.signed σ θ).null.L p))) 2
      (((P.signed σ θ).face v).restrict {p | S.t p ∈ Icc r s}) ≤ flux P s :=
  flux_le.mp le_rfl σ θ v r hr

/-- `Φ₂(0) = 0`. -/
theorem flux_zero (P : Phases S) : flux P 0 = 0 := by
  refine le_antisymm (flux_le.mpr fun σ θ v r hr => ?_) zero_le
  have hz : (P.signed σ θ).face v {p | S.t p ∈ Icc r 0} = 0 :=
    measure_mono_null (fun p hp => hp.2.antisymm (hr.1.trans hp.1))
      ((P.signed σ θ).face_time v 0)
  rw [Measure.restrict_eq_zero.mpr hz,eLpNorm_measure_zero]

theorem flux_mono (P : Phases S) : Monotone (flux P) := fun q s h => by
  refine flux_le.mpr fun σ θ v r hr => le_trans ?_ (flux_term P s σ θ v hr)
  have hi : {p | S.t p ∈ Icc r q} ⊆ {p | S.t p ∈ Icc r s} := fun p hp => ⟨hp.1,hp.2.trans h⟩
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hi le_rfl)

/-- The increment of the square of the curvature flux. -/
theorem flux_increment {Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero} {P : Phases S} {C : ℝ}
    (hn : ∀ p, S.n p ≤ 1) (hC : Terminal.ChartComparison (P.inLabels Ψ) C) {q s : ℝ} (hq : 0 ≤ q)
    (hs : s ≤ S.τ) :
    flux P s ^ 2 ≤ flux P q ^ 2 +
      ENNReal.ofReal (2 * C ^ 3 * (s - q)) * curvatureSup S q s ^ 2 := by
  have hC₀ : 0 ≤ 2 * C ^ 3 := mul_nonneg zero_le_two (pow_nonneg (zero_le_one.trans hC.one_le) 3)
  refine root_le.mp (flux_le.mpr fun σ θ v r hr => root_le.mpr ?_)
  let h := P.signed σ θ
  let F : S.M → ℝ := fun p => arrayNorm (S.RL p (h.null.L p))
  have hF : Measurable fun p => ‖F p‖ₑ ^ 2 :=
    (contraction_continuous h).measurable.enorm.pow_const 2
  have hsub : {p | S.t p ∈ Icc r s} ⊆ {p | S.t p ∈ Icc r q} ∪ {p | S.t p ∈ Ioc q s} := by
    intro p hp
    rcases le_or_gt (S.t p) q with ht | ht
    · exact Or.inl ⟨hp.1,ht⟩
    · exact Or.inr ⟨ht,hp.2⟩
  have hlate : ∫⁻ p in {p | S.t p ∈ Ioc q s}, ‖F p‖ₑ ^ 2 ∂h.face v ≤
      ENNReal.ofReal (2 * C ^ 3 * (s - q)) * curvatureSup S q s ^ 2 := by
    have hJ : Ioc q s ⊆ S.J.carrier := fun u hu => ⟨hq.trans hu.1.le,hu.2.trans hs⟩
    rw [face_times h hF v measurableSet_Ioc,inter_eq_left.mpr hJ]
    calc _ ≤ ∫⁻ _ in Ioc q s, ENNReal.ofReal (2 * C ^ 3) * curvatureSup S q s ^ 2 := by
          refine setLIntegral_mono measurable_const fun u hu => ?_
          let t : S.J := ⟨u,hq.trans hu.1.le,hu.2.trans hs⟩
          refine (section_flux hn hC t σ θ v).trans (mul_le_mul_right ?_ _)
          rw [← curvatureNorm_sq]
          exact pow_le_pow_left' (le_iSup₂ (f := fun (t : S.J) (_ : (t:ℝ) ∈ Icc q s) =>
            curvatureNorm S t) t ⟨hu.1.le,hu.2⟩) 2
      _ = _ := by
          rw [setLIntegral_const,Real.volume_Ioc,ENNReal.ofReal_mul hC₀]
          ring
  calc _ = ∫⁻ p in {p | S.t p ∈ Icc r s}, ‖F p‖ₑ ^ 2 ∂h.face v := square_norm _ _
    _ ≤ ∫⁻ p in {p | S.t p ∈ Icc r q}, ‖F p‖ₑ ^ 2 ∂h.face v +
        ∫⁻ p in {p | S.t p ∈ Ioc q s}, ‖F p‖ₑ ^ 2 ∂h.face v :=
      (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    _ ≤ _ := add_le_add ?_ hlate
  rw [← square_norm]
  exact pow_le_pow_left' (flux_term P q σ θ v hr) 2

/-! ### The bootstrap quantity (B2) -/

section Prefix

variable {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

/-- The contraction of the curvature with the generator restricts to a prefix. -/
theorem contraction_restrict {σ : ℝ} {w : S.M → ℝ} (h : S.Signed σ w)
    (p : (S.restrict h₀ hs).M) (a : Fin 4 × Fin 4 × Fin 4) :
    (S.restrict h₀ hs).RL p ((h.restrict h₀ hs).null.L p) a =
      S.RL (S.inc h₀ hs p) (h.null.L (S.inc h₀ hs p)) a := by
  have hL : mfderiv A₄ A₄ (S.inc h₀ hs) p ((h.restrict h₀ hs).null.L p) =
      h.null.L (S.inc h₀ hs p) :=
    h.null.cut_L (S.cutting h₀ hs) S.maximal.space (S.window h₀ hs) p
  have H := (S.restrict h₀ hs).metric.toSmoothMetric.jet_map S.metric.toSmoothMetric
    ((S.inc_smooth h₀ hs).mdifferentiable (by simp)) (S.inc_extensions h₀ hs) rfl
    (S.inc_metric h₀ hs) 0 p ![(S.restrict h₀ hs).e a.1 p,(S.restrict h₀ hs).e a.2.1 p,
      (S.restrict h₀ hs).e a.2.2 p,(h.restrict h₀ hs).null.L p]
  refine H.trans (congrArg (S.metric.toSmoothMetric.jet 0 (S.inc h₀ hs p)) (funext fun i => ?_))
  fin_cases i
  · exact S.inc_frame h₀ hs a.1 p
  · exact S.inc_frame h₀ hs a.2.1 p
  · exact S.inc_frame h₀ hs a.2.2 p
  · exact hL

/-- A norm on a cut face of the prefix is the norm on the same cut of the full face. -/
theorem face_norm {σ : ℝ} {w : S.M → ℝ} (h : S.Signed σ w) (v : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (F : S.M → ℝ) :
    eLpNorm (F ∘ S.inc h₀ hs) 2
        (((h.restrict h₀ hs).face v).restrict {p | (S.restrict h₀ hs).t p ∈ Icc r s}) =
      eLpNorm F 2 ((h.face v).restrict {p | S.t p ∈ Icc r s}) := by
  have he : MeasurableEmbedding (S.inc h₀ hs) := (S.inc_embedding h₀ hs).measurableEmbedding
  have hm := time_measurable (S := S) (measurableSet_Icc (a := r) (b := s))
  have hi : {p | S.t p ∈ Icc r s} ∩ {p | S.t p ∈ Icc 0 s} = {p | S.t p ∈ Icc r s} :=
    inter_eq_left.mpr fun p hp => ⟨hr.trans hp.1,hp.2⟩
  have hs' : {p : (S.restrict h₀ hs).M | (S.restrict h₀ hs).t p ∈ Icc r s} =
      S.inc h₀ hs ⁻¹' {p | S.t p ∈ Icc r s} := rfl
  rw [← he.eLpNorm_map_measure,hs',← he.restrict_map,h.restrict_face h₀ hs v,
    Measure.restrict_restrict hm,hi]

/-- For positive end times `Φ₂` is the quantity (B2) of the fixed-phase convention. -/
theorem flux_eq (P : Phases S) : flux P s = S.Φ P.fixed .b2 h₀ hs := by
  have key (σ : Sign) (θ : Sphere) (v : ℝ) {r : ℝ} (hr : 0 ≤ r) :
      eLpNorm (fun p => arrayNorm ((S.restrict h₀ hs).RL p
        (((P.signed σ θ).restrict h₀ hs).null.L p))) 2 ((((P.signed σ θ).restrict h₀ hs).face
          v).restrict {p | (S.restrict h₀ hs).t p ∈ Icc r s}) =
      eLpNorm (fun p => arrayNorm (S.RL p ((P.signed σ θ).null.L p))) 2
        (((P.signed σ θ).face v).restrict {p | S.t p ∈ Icc r s}) := by
    rw [← face_norm h₀ hs (P.signed σ θ) v hr]
    exact congrArg (fun F => eLpNorm F 2 _) (funext fun p => congrArg arrayNorm
      (funext (contraction_restrict h₀ hs (P.signed σ θ) p)))
  refine le_antisymm (flux_le.mpr fun σ θ v r hr => ?_) ?_
  · rcases le_or_gt s r with h | h
    · have hz : (P.signed σ θ).face v {p | S.t p ∈ Icc r s} = 0 :=
        measure_mono_null (fun p hp => hp.2.antisymm (h.trans hp.1))
          ((P.signed σ θ).face_time v s)
      rw [Measure.restrict_eq_zero.mpr hz,eLpNorm_measure_zero]
      exact zero_le
    · rw [← key σ θ v hr.1]
      exact le_iSup_of_le σ (le_iSup_of_le θ (le_iSup_of_le v
        (le_iSup₂_of_le r ⟨hr.1,h⟩ le_rfl)))
  · refine iSup_le fun σ => iSup_le fun θ => iSup_le fun v => iSup₂_le fun r hr => ?_
    have hr' : r ∈ Ico 0 s := hr
    exact (key σ θ v hr'.1).trans_le (flux_term P s σ θ v ⟨hr'.1,hr'.2.trans_le hs⟩)

end Prefix

end Curvature.LowReference.TimeWindow
