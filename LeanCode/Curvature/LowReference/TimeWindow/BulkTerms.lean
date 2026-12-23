import Curvature.LowReference.TimeWindow.Between
import Curvature.LowReference.TimeWindow.CurvatureTrace
import Curvature.LowReference.TimeWindow.FrameGradient
import Curvature.LowReference.TimeWindow.WindowPaths

/-!
# Integrated bootstrap terms in fixed volume

Lemma `st:fd180-3:bulk-terms`. On a smooth maximal normal slab with `0 < n ≤ 1`, a smooth adapted
Coulomb frame and the two regularity fields of `st:fm180-3:window-regularity`, the squares of the
three integrated terms of (B4), of (B11) and of the source norm `‖∂(□B)‖` on `[0,s]` are the
integrals over `[0,s]` of bounded nonnegative Borel functions, which do not depend on `s`. The
integrands are the squares of the slice norms, for the source with the lapse in the integral.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

open Bel (ChartPoint)
open Connection.Temporal (interPath_iff)
open Coulomb.TimeRecord (WindowRegularity waveEntries)
open Coulomb.Window (LpPath densityMeasure)
open Harmonic (X)
open Optical.Lapse (Framed slab)
open Strategy (Pair Slab)

universe u

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

/-- The square of `Z(s)` is the integral over `[0,s]` of one bounded nonnegative Borel function, for
`0 ≤ s ≤ T`. The function is extended by zero to the real line. -/
def BulkTerm (T : ℝ) (Z : ℝ → ℝ≥0∞) : Prop :=
  ∃ h : ℝ → ℝ, Measurable h ∧ (∃ K : ℝ, ∀ t, 0 ≤ h t ∧ h t ≤ K) ∧
    ∀ s ∈ Icc 0 T, Z s < ⊤ ∧ (Z s).toReal ^ 2 = ∫ t in (0:ℝ)..s, h t

theorem extended_square {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞) (μ : Measure α) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, f x ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) (by norm_num)
  simpa only [NNReal.coe_ofNat,ENNReal.rpow_ofNat,ENNReal.coe_ofNat,enorm_eq_self] using h

variable {S : Slab.{u}}

/-- Bounded slice norms of a Borel field give a bounded Borel integrand. -/
theorem bulk_of_slices {F : S.M → ℝ} (hF : Measurable F) {q : ℝ≥0∞} {Z : ℝ → ℝ≥0∞} {K : ℝ≥0}
    (hK : ∀ u ∈ Icc 0 S.τ, S.slice q F u ≤ K)
    (hZ : ∀ s ∈ Icc 0 S.τ, Z s ^ 2 = ∫⁻ u in Icc 0 s, S.slice q F u ^ 2) : BulkTerm S.τ Z := by
  let g : ℝ → ℝ := fun u => (S.slice q F u).toReal ^ 2
  let h : ℝ → ℝ := (Icc 0 S.τ).indicator g
  have hin (t : ℝ) (ht : t ∈ Icc 0 S.τ) : h t = g t := indicator_of_mem ht g
  have hout (t : ℝ) (ht : t ∉ Icc 0 S.τ) : h t = 0 := indicator_of_notMem ht g
  have hm : Measurable h := by
    refine measurable_of_restrict_of_restrict_compl (s := Icc 0 S.τ) measurableSet_Icc ?_ ?_
    · have h₁ : (Icc 0 S.τ).restrict h = fun u : S.J => (S.slice q F u).toReal ^ 2 :=
        funext fun u => hin u u.property
      rw [h₁]
      exact (S.measurable_slice hF q).ennreal_toReal.pow_const 2
    · have h₁ : (Icc 0 S.τ)ᶜ.restrict h = fun _ => 0 := funext fun u => hout u u.property
      rw [h₁]
      exact measurable_const
  have hb (t : ℝ) : 0 ≤ h t ∧ h t ≤ (K:ℝ) ^ 2 := by
    by_cases ht : t ∈ Icc 0 S.τ
    · rw [hin t ht]
      exact ⟨sq_nonneg _,pow_le_pow_left₀ ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.coe_ne_top (hK t ht)) 2⟩
    · rw [hout t ht]
      exact ⟨le_rfl,sq_nonneg _⟩
  refine ⟨h,hm,⟨(K:ℝ) ^ 2,hb⟩,fun s hs => ?_⟩
  have hi : IntegrableOn h (Icc 0 s) :=
    Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hm.aestronglyMeasurable
      (M := (K:ℝ) ^ 2) (.of_forall fun t => by
        rw [Real.norm_of_nonneg (hb t).1]
        exact (hb t).2)
  have he : Z s ^ 2 = ENNReal.ofReal (∫ t in Icc 0 s, h t) := by
    rw [hZ s hs,ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun t => (hb t).1)]
    refine setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    have hu' : u ∈ Icc 0 S.τ := ⟨hu.1,hu.2.trans hs.2⟩
    have hf := (hK u hu').trans_lt ENNReal.coe_lt_top
    change _ = ENNReal.ofReal (h u)
    rw [hin u hu',ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hf.ne]
  have hz : Z s < ⊤ := by
    by_contra hn
    rw [not_lt_top_iff.mp hn] at he
    simp at he
  refine ⟨hz,?_⟩
  rw [intervalIntegral.integral_of_le hs.1,← integral_Icc_eq_integral_Ioc,← ENNReal.toReal_pow,he,
    ENNReal.toReal_ofReal (integral_nonneg fun t => (hb t).1)]

/-- The square of a norm in `L²_t L^q_x` over `[0,s]`. -/
theorem mixed_square (q : ℝ≥0∞) (F : S.M → ℝ) (s : ℝ) :
    S.mixed (Ioo 0 s) 2 q F ^ 2 = ∫⁻ u in Icc 0 s, S.slice q F u ^ 2 := by
  rw [S.mixed_open,Slab.mixed,extended_square]

/-- The norm `‖∂(□B)‖₂` over the prefix `[0,s]` for its smooth normalized potential, and zero at
`s = 0`. -/
def sourceTerm (S : Slab.{u}) (s : ℝ) : ℝ≥0∞ :=
  open Classical in if h : 0 < s ∧ s ≤ S.τ then (S.restrict h.1 h.2).sourceNorm else 0

theorem sourceTerm_zero : sourceTerm S 0 = 0 := dif_neg fun h => h.1.false

section Regular

variable {Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero} {V : Fin 3 × Pair → S.M → ℝ}

theorem box_entries_smooth (hV : S.SmoothPotential V) (a : Fin 3 × Pair) :
    SmoothScalar A₄ (S.setting.box (V a)) := Atoms.smooth_box S.setting (hV.smooth a)

/-- The source norm of a prefix is the norm of the original field over the prefix. -/
theorem sourceTerm_eq (hV : S.SmoothPotential V) {s : ℝ} (hs : s ∈ Icc 0 S.τ) :
    sourceTerm S s = S.total s (S.len (S.grad fun a => S.setting.box (V a))) := by
  rcases hs.1.eq_or_lt with rfl | h₀
  · have hm : S.dM (S.cut 0) = 0 := measure_mono_null
      (fun p hp => Or.inl (hp.2.antisymm hp.1)) S.caps_null
    rw [sourceTerm_zero,Slab.total,Measure.restrict_eq_zero.mpr hm,eLpNorm_measure_zero]
  have hV' : (S.restrict h₀ hs.2).SmoothPotential fun a => V a ∘ S.inc h₀ hs.2 :=
    ⟨(hV.potential.restrict h₀ hs.2).mono (Icc_subset_Icc_right hs.2),
      fun a => Slab.scalar_inc h₀ hs.2 (hV.smooth a)⟩
  have hg : (S.restrict h₀ hs.2).len ((S.restrict h₀ hs.2).grad fun a =>
      (S.restrict h₀ hs.2).setting.box (V a ∘ S.inc h₀ hs.2)) =
        S.len (S.grad fun a => S.setting.box (V a)) ∘ S.inc h₀ hs.2 := by
    have hb : (fun a => (S.restrict h₀ hs.2).setting.box (V a ∘ S.inc h₀ hs.2)) =
        fun a => S.setting.box (V a) ∘ S.inc h₀ hs.2 :=
      funext fun a => restrict_box S h₀ hs.2 (hV.smooth a)
    rw [hb,funext (Slab.restrict_grad h₀ hs.2 (box_entries_smooth hV))]
    exact Slab.restrict_len h₀ hs.2 _
  have he : sourceTerm S s = (S.restrict h₀ hs.2).sourceNorm := dif_pos ⟨h₀,hs.2⟩
  rw [he,Slab.sourceNorm_eq hV',hg,total_prefix]

/-- The slice norms of `∂(□B)` are bounded along the wave path of the record. The square sum of the
frame derivatives is at most `Λ|D_x(□B)|²`. -/
theorem source_slices (h : WindowRegularity S Ψ V) : ∃ K : ℝ≥0, ∀ u ∈ Icc 0 S.τ,
    S.slice 2 (S.len (S.grad fun a => S.setting.box (V a))) u ≤ K := by
  obtain ⟨Λ,hΛ,hc⟩ := h.spatial.comparison
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  have hz₀ (x : X) : ((0:ℝ),x) ∈ slab S.τ := ⟨left_mem_Icc.mpr S.positive.le,mem_univ x⟩
  have hs := box_entries_smooth h.temporal.potential
  have hW (k : Fin 3 × Pair) : ContDiffOn ℝ ∞ (waveEntries S Ψ V k) (slab S.τ) :=
    (smooth_iff S.positive).mp (Optical.Lapse.Labels.scalar_smooth (S.coords_product Ψ) (hs k))
  have hl : InLabels Ψ (fun a => S.setting.box (V a)) (waveEntries S Ψ V) := fun _ _ _ => rfl
  obtain ⟨K,hK,hn⟩ := density_constant (E := Sobolev.Gradient 3 (EuclideanSpace ℝ (Fin 3 × Pair)))
    (Real.rpow_pos_of_pos hΛ₀ _) (density_mem S Ψ hΛ fun x => hc (0,x) (hz₀ x)) 2
  have hP := h.temporal.wave
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr S.positive.le)
    (path_continuous one_le_two hP)
  have hb (u : ℝ) (hu : u ∈ Icc 0 S.τ) :
      S.slice 2 (S.len (S.grad fun a => S.setting.box (V a))) u ≤ ENNReal.ofReal √Λ * (K *
        eLpNorm (fun x : X => spaceGradient (arrayField (waveEntries S Ψ V)) (r,x)) 2 volume) := by
    rw [(hl.grad hs).slice 2 hu]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := √Λ)
      (g := fun x : X => spaceGradient (arrayField (waveEntries S Ψ V)) (u,x))
      (.of_forall fun x => ?_) 2).trans (mul_le_mul_right ((hn _).trans
        (mul_le_mul_right (hm hu) _)) _)
    have hz : ((u,x) : ChartPoint) ∈ slab S.τ := ⟨hu,mem_univ x⟩
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow,Real.sq_sqrt hΛ₀.le]
    exact frame_gradient_le (S.framed Ψ) hz hΛ₀ (fun v => (hc _ hz v).1) hW
  have hf : ENNReal.ofReal √Λ * (K * eLpNorm (fun x : X =>
      spaceGradient (arrayField (waveEntries S Ψ V)) (r,x)) 2 volume) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hK (hP.finite r hr).ne)
  refine ⟨_,fun u hu => (hb u hu).trans_eq (ENNReal.coe_toNNReal hf).symm⟩

/-- The square of the source norm is the time integral of `∫ n |∂(□B)|² dμ_t`. -/
theorem source_bulk (hn : ∀ p, S.n p ≤ 1) (h : WindowRegularity S Ψ V) :
    BulkTerm S.τ (sourceTerm S) := by
  let f : S.M → ℝ := S.len (S.grad fun a => S.setting.box (V a))
  let F : S.M → ℝ := fun p => f p * √(S.n p)
  have hs := box_entries_smooth h.temporal.potential
  have hf : Measurable f := (S.len_continuous fun a =>
    (Coarea.scalar_contMDiff (Slab.grad_smooth hs a)).continuous).measurable
  have hF : Measurable F :=
    hf.mul (Coarea.scalar_contMDiff S.n_smooth).continuous.measurable.sqrt
  obtain ⟨K,hK⟩ := source_slices h
  refine bulk_of_slices hF (q := 2) (K := K) (fun u hu => le_trans ?_ (hK u hu)) fun s hs => ?_
  · refine eLpNorm_mono fun z => ?_
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (hn _)
  · rw [sourceTerm_eq h.temporal.potential hs,S.total_sq hf hs.2]
    refine lintegral_congr fun u => ?_
    rw [Slab.slice,square_norm]
    refine lintegral_congr fun z => ?_
    rw [enorm_mul,mul_pow,enorm_square √_,Real.sq_sqrt (S.n_pos _).le]

/-- **Lemma** `st:fd180-3:bulk-terms`: the three integrated terms of (B4), (B11) and the source
norm. -/
theorem bulk_terms (hn : ∀ p, S.n p ≤ 1) (h : WindowRegularity S Ψ V) :
    BulkTerm S.τ (fun s => S.mixed (Ioo 0 s) 2 ⊤ (S.len S.A₀)) ∧
    BulkTerm S.τ (fun s => S.mixed (Ioo 0 s) 2 (42/13) (S.len (S.time S.A₀))) ∧
    BulkTerm S.τ (fun s => S.mixed (Ioo 0 s) 2 (14/9) (S.len (S.grad (S.time S.A₀)))) ∧
    BulkTerm S.τ (fun s => S.mixed (Ioo 0 s) 2 7 (S.len S.A)) ∧
    BulkTerm S.τ (sourceTerm S) := by
  obtain ⟨Λ,hΛ,hc⟩ := h.spatial.comparison
  have hg (x v : X) := hc (0,x) ⟨left_mem_Icc.mpr S.positive.le,mem_univ _⟩ v
  have hf {ι : Type} [Fintype ι] {U : ι → S.M → ℝ} (hU : ∀ a, SmoothScalar A₄ (U a)) :
      Measurable (S.len U) :=
    (S.len_continuous fun a => (Coarea.scalar_contMDiff (hU a)).continuous).measurable
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨-,K,hK⟩ := (temporal_labels (Ψ := Ψ)).path hΛ hg le_top
      ((interPath_iff (by simp)).mp h.temporal.temporal ⊤ (by simp))
    exact bulk_of_slices (hf S.A₀_smooth) hK fun s _ => mixed_square _ _ s
  · obtain ⟨-,K,hK⟩ := ((temporal_labels (Ψ := Ψ)).time S.A₀_smooth).path hΛ hg
      (by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num) h.temporal.time
    exact bulk_of_slices (hf (Slab.time_smooth S.A₀_smooth)) hK fun s _ => mixed_square _ _ s
  · obtain ⟨-,K,hK⟩ := (((temporal_labels (Ψ := Ψ)).time S.A₀_smooth).grad
      (Slab.time_smooth S.A₀_smooth)).path hΛ hg
      (by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num) h.temporal.time_gradient
    exact bulk_of_slices (hf (Slab.grad_smooth (Slab.time_smooth S.A₀_smooth))) hK
      fun s _ => mixed_square _ _ s
  · obtain ⟨-,K,hK⟩ := (spatial_labels (Ψ := Ψ)).path hΛ hg one_le_two h.spatial.connection
    obtain ⟨C,hC⟩ := h.spatial.connection_bounded
    have hC' (u : ℝ) (hu : u ∈ Icc 0 S.τ) : S.slice ⊤ (S.len S.A) u ≤ ENNReal.ofReal C := by
      rw [(spatial_labels (Ψ := Ψ)).slice ⊤ hu,eLpNorm_exponent_top]
      exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x => hC (u,x) ⟨hu,mem_univ _⟩)
    have hw := Connection.Temporal.top_weights (r := 7) (by norm_num)
    have hs (u : ℝ) (hu : u ∈ Icc 0 S.τ) : S.slice 7 (S.len S.A) u ≤
        (((K:ℝ≥0∞) ^ (1 - (1 - 2 / 7 : ℝ)) * ENNReal.ofReal C ^ (1 - 2 / 7 : ℝ)).toNNReal :
          ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        ENNReal.coe_ne_top) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))]
      have hm : Measurable fun z : S.Leaf S.zero => ‖S.len S.A (S.X (u,z))‖ :=
        ((hf S.A_smooth).comp (continuous_subtype_val.comp
          (S.flow ⟨u,hu⟩).continuous).measurable).norm
      have hi := Sequence.interpolation (μ := S.μ S.zero) hm hw.1 hw.2
      rw [ENNReal.ofReal_ofNat] at hi
      exact hi.trans (mul_le_mul' (ENNReal.rpow_le_rpow (hK u hu) (by norm_num))
        (ENNReal.rpow_le_rpow (hC' u hu) (by norm_num)))
    exact bulk_of_slices (hf S.A_smooth) hs fun s _ => mixed_square _ _ s
  · exact source_bulk hn h

end Regular

end Curvature.LowReference.TimeWindow
