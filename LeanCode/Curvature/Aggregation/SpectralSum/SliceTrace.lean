import Curvature.Aggregation.SpectralSum.OwnNorms
import Curvature.Optical.Lapse.Trace.Array
import Curvature.TransportCap.Products

/-!
# From the slices to the sections

For Lemma `st:fd147-1:tensor-annuli`, step 1. In the transported chart of a slice the metric has the
comparison `K` and the lapse is at least one half. The transverse trace inequality for a real scalar
`Z` therefore gives `‖Z‖²_{L²(dA_t)} ≤ 2(4K)³‖Z‖_{2,t}‖∇Z‖_{2,t}` on every section. By integration
in time the same bound holds on the faces. It applies to the entries of the frame connection.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (sliceVolume)
open SpectralSum
open TransportCap (Plane Regular)

namespace SpectralSum

section Chart

variable {J : Time.Domain} {D : NormalSlab J Space Space} {v : ℝ × Space → ℝ} {K t : ℝ}
    (c : TransportCap.SliceChart D v K) (h : Regular D v) (hK : 1 ≤ K) (ht : t ∈ J.carrier)
include c h hK ht

/-- Lebesgue measure of the labels is at most `2K dμ_t`. -/
theorem labels_le (hb : ∀ x, 1/2 ≤ TransportCap.lapse D v (t,x)) :
    ((volume : Measure ℝ).prod (volume : Measure Plane)).map (c.x t) ≤
      ENNReal.ofReal (2*K) • sliceVolume D t := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have hm : Measurable (c.x t) := (c.smooth_x t ht).continuous.measurable
  have h1 : sliceVolume D t s = ∫⁻ z : ℝ × Plane, ENNReal.ofReal (c.areaDensity t z) *
      (s.indicator 1 (c.x t z) * ENNReal.ofReal (TransportCap.lapse D v (t,c.x t z))) := by
    rw [← c.lintegral_slice h ht (measurable_one.indicator hs),lintegral_indicator_one hs]
  have h2 : ((volume : Measure ℝ).prod (volume : Measure Plane)) (c.x t ⁻¹' s) =
      ∫⁻ z : ℝ × Plane, s.indicator (1 : Space → ℝ≥0∞) (c.x t z) := by
    rw [← lintegral_indicator_one (hm hs)]
    rfl
  rw [Measure.map_apply hm hs,Measure.smul_apply,smul_eq_mul,h1,h2,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have h3 := (c.areaDensity_bounds hK ht z).1
  have h4 := hb (c.x t z)
  have h5 : 1 ≤ 2 * K * (c.areaDensity t z * TransportCap.lapse D v (t,c.x t z)) := by
    have h6 : K⁻¹ * (1/2) ≤ c.areaDensity t z * TransportCap.lapse D v (t,c.x t z) :=
      mul_le_mul h3 h4 (by norm_num) ((inv_pos.mpr hK0).le.trans h3)
    have h7 : 2 * K * (K⁻¹ * (1/2)) = 1 := by
      field_simp
    exact h7.symm.trans_le (mul_le_mul_of_nonneg_left h6 (by positivity))
  have h8 : 1 ≤ ENNReal.ofReal (2*K) * (ENNReal.ofReal (c.areaDensity t z) *
      ENNReal.ofReal (TransportCap.lapse D v (t,c.x t z))) := by
    rw [← ENNReal.ofReal_mul ((inv_pos.mpr hK0).le.trans h3),← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.one_le_ofReal.mpr h5
  calc s.indicator (1 : Space → ℝ≥0∞) (c.x t z)
      = 1 * s.indicator (1 : Space → ℝ≥0∞) (c.x t z) := (one_mul _).symm
    _ ≤ _ := mul_le_mul' h8 le_rfl
    _ = _ := by ring

/-- The area of a section is at most `K` times Lebesgue measure of its labels. -/
theorem area_labels_le (s : ℝ) : TransportCap.area D v t s ≤
    ENNReal.ofReal K • (volume : Measure Plane).map fun y => c.x t (s,y) := by
  have hm : Measurable fun y : Plane => c.x t (s,y) :=
    ((c.smooth_x t ht).continuous.comp (continuous_const.prodMk continuous_id)).measurable
  rw [c.area_eq h ht s,← Measure.map_smul,← withDensity_const]
  exact Measure.map_mono (withDensity_mono (.of_forall fun y =>
    ENNReal.ofReal_le_ofReal (c.areaDensity_bounds hK ht (s,y)).2)) hm

/-- The transverse trace inequality in the chart, for a scalar `u` and a bound `V` of the length of
its slice gradient. -/
theorem chart_trace (hb : ∀ x, 1/2 ≤ TransportCap.lapse D v (t,x)) {u : Space → ℝ}
    (hu : ContDiff ℝ 1 u) {V : Space → ℝ} (hV : Measurable V) (h0 : ∀ x, 0 ≤ V x)
    (hd : ∀ x w, |fderiv ℝ u x w| ≤ √(D.slice (t,x) w w) * V x)
    (hi : eLpNorm u 2 (sliceVolume D t) < ⊤) (s : ℝ) :
    ∫⁻ x, ‖u x‖ₑ ^ (2:ℝ) ∂TransportCap.area D v t s ≤ 2 * ENNReal.ofReal (4*K) ^ 3 *
      eLpNorm u 2 (sliceVolume D t) * eLpNorm V 2 (sliceVolume D t) := by
  have hc := c.smooth_x t ht
  have hl : ∀ y : Plane, ContDiff ℝ ∞ fun s : ℝ => c.x t (s,y) := fun y =>
    hc.comp (contDiff_id.prodMk contDiff_const)
  have hK4 : 1 ≤ 4*K := by linarith
  have h1 : 2*K ≤ (4*K) ^ (3/2:ℝ) := by
    have h2 := Real.rpow_le_rpow_of_exponent_le hK4 (show (1:ℝ) ≤ 3/2 by norm_num)
    rw [Real.rpow_one] at h2
    linarith
  have hspeed (z : ℝ × Plane) :
      √(D.slice (t,c.x t z) (fderiv ℝ (c.x t) z (1,0)) (fderiv ℝ (c.x t) z (1,0))) ≤ √(4*K) := by
    refine Real.sqrt_le_sqrt ((c.label t ht z (1,0)).2.trans ?_)
    norm_num
    linarith
  have H := Optical.Lapse.array_trace (μ := sliceVolume D t) (ν := (volume : Measure Plane))
    (Φ := c.x t) (σ := fun s => TransportCap.area D v t s) (u := u) (D := V) (K := 4*K) (m := 2)
    (p := 2) (q := 2) hc.continuous.measurable hK4
    ((labels_le c h hK ht hb).trans (Measure.le_iff.mpr fun s _ => by
      rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal h1) le_rfl))
    (fun s => (area_labels_le c h hK ht s).trans (Measure.le_iff.mpr fun s _ => by
      rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl))
    (Real.holderConjugate_iff.mpr (by norm_num)) le_rfl hu.continuous.norm.measurable
    (by norm_num; exact hi) hV.aemeasurable
    (fun y => hu.comp ((hl y).of_le (by simp))) (fun s y => by
      have hF : HasFDerivAt (c.x t) (fderiv ℝ (c.x t) (s,y)) (s,y) :=
        (hc.differentiable (by simp) (s,y)).hasFDerivAt
      have hl : HasDerivAt (fun s : ℝ => (s,y)) ((1:ℝ),(0:Plane)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
      have h3 : HasDerivAt (fun s : ℝ => c.x t (s,y)) (fderiv ℝ (c.x t) (s,y) (1,0)) s :=
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s,y)) s hF hl
      have h4 := ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h3).deriv
      refine (congrArg norm h4).trans_le ((hd _ _).trans ?_)
      exact mul_le_mul_of_nonneg_right (hspeed (s,y)) (h0 _)) s
  generalize 4*K = R at H ⊢
  norm_num [show (2:ℝ) - 1 = 1 by norm_num] at H
  exact_mod_cast H

end Chart

/-- A square bound with a constant at least one gives a bound for the norm. -/
theorem norm_of_trace {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {u : Y → ℝ} {K a : ℝ}
    (hK : 1 ≤ K) (ha : 0 ≤ a) {P Q : ℝ≥0∞} (hP : P ≤ ENNReal.ofReal a) (hQ : Q ≤ ENNReal.ofReal a)
    (h : ∫⁻ y, ‖u y‖ₑ ^ (2:ℝ) ∂μ ≤ 2 * ENNReal.ofReal (4*K) ^ 3 * P * Q) :
    eLpNorm u 2 μ ≤ ENNReal.ofReal (128 * K ^ 3 * a) := by
  have h1 : eLpNorm u 2 μ ^ 2 ≤ ENNReal.ofReal (128 * K ^ 3 * a) ^ 2 := by
    rw [← eLpNorm_enorm,TensorCoarea.length_square]
    simp only [ENNReal.rpow_two] at h
    refine h.trans ((mul_le_mul' (mul_le_mul' le_rfl hP) hQ).trans ?_)
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 1 ≤ 128 * K ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hK]
    have h4 : 2 * (4*K) ^ 3 * a * a = (128 * K ^ 3) * a ^ 2 := by ring
    rw [h4,mul_pow,sq (128 * K ^ 3)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h3) (sq_nonneg a)
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp h1

end SpectralSum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η) {f : ℝ × Space → ℝ} {a : ℝ}

/-- `|∂_wf| ≤ |w||∇f|`. -/
theorem slope_le {x : ℝ × Space} (hx : x.1 ∈ Icc 0 S) (f : ℝ × Space → ℝ) (w : Space) :
    |spaceD f x w| ≤ X.datum.slab.length x w * X.opticalSlab.gradLength f x := by
  rw [← X.slope_pair hx f w,mul_comm]
  exact Optical.Buffer.slice_abs_le (D := X.datum.slab) hx _ _

/-- Slice norms at most `a` of a smooth scalar and of its gradient give the bound `128K³a` for the
norm on every section. -/
theorem section_trace (hf : ContDiffOn ℝ ∞ f (closedSlab S)) (ha : 0 ≤ a) {t : ℝ}
    (ht : t ∈ Icc 0 S) (h₁ : eLpNorm (fun x => f (t,x)) 2 (X.sliceMeasure t) ≤ ENNReal.ofReal a)
    (h₂ : eLpNorm (fun x => X.opticalSlab.gradLength f (t,x)) 2 (X.sliceMeasure t) ≤
      ENNReal.ofReal a) (v : ℝ) (θ : Sphere) :
    eLpNorm (fun x => f (t,x)) 2 (X.area t v θ) ≤ ENNReal.ofReal (128 * C.K ^ 3 * a) := by
  have hs : ContDiff ℝ ∞ fun x => f (t,x) := (SmoothAmp.of_space hf).slice ht θ
  have hg : Continuous fun x => X.opticalSlab.gradLength f (t,x) :=
    (X.gradLength_continuous hf).comp_continuous (f := fun x : Space => (t,x)) (by fun_prop)
      fun x => ⟨ht,mem_univ _⟩
  have hr : Regular X.datum.slab (X.phase.phase θ) := TransportCap.of_phase X.phase (mem_univ θ)
  have hb (x : Space) : 1/2 ≤ TransportCap.lapse X.datum.slab (X.phase.phase θ) (t,x) := by
    rw [TransportCap.lapse_phase X.phase (p := (t,x)) ht (mem_univ θ)]
    exact (X.lapse_near (x := (t,x)) ht θ).2.1
  have H := chart_trace (X.charts.chart θ).toSliceChart hr C.one_le_K ht hb (hs.of_le (by simp))
    hg.measurable (fun x => Real.sqrt_nonneg _) (fun x w => X.slope_le (x := (t,x)) ht f w)
    (h₁.trans_lt ENNReal.ofReal_lt_top) v
  rw [TransportCap.area_phase X.phase (mem_univ θ)] at H
  exact norm_of_trace C.one_le_K ha h₁ h₂ H

/-- The bound on the faces, by integration in time and `S ≤ 1`. -/
theorem own_trace (hf : ContDiffOn ℝ ∞ f (closedSlab S)) (ha : 0 ≤ a)
    (h : ∀ t ∈ Icc 0 S, eLpNorm (fun x => f (t,x)) 2 (X.sliceMeasure t) +
      eLpNorm (fun x => X.opticalSlab.gradLength f (t,x)) 2 (X.sliceMeasure t) ≤
        ENNReal.ofReal a) : X.Own (fun x _ => f x) (128 * C.K ^ 3 * a) := by
  have hK : 0 ≤ C.K := zero_le_one.trans C.one_le_K
  refine ⟨.of_space hf,by positivity,(X.ownNorm_le_section fun _ => hf.continuousOn).trans ?_⟩
  refine iSup_le fun θ => iSup₂_le fun t ht => iSup_le fun v => ?_
  refine (eLpNorm_enorm _).trans_le ?_
  exact X.section_trace hf ha ht (le_self_add.trans (h t ht)) (le_add_self.trans (h t ht)) v θ

end SignedPrefix

namespace PhysicalData

variable {C : PhysicalChoices p} {S η : ℝ} (D : PhysicalData C S η)

theorem entry_smooth (i k l : Fin 3) :
    ContDiffOn ℝ ∞ (frameEntry D.frame i k l) (closedSlab S) :=
  D.coefficient_smooth (D.frame_contDiff D.frame k) (D.frame_contDiff D.frame i)
    (D.frame_contDiff D.frame l)

/-- The entries of the frame connection are `O(η)` on the faces. -/
theorem entry_own (i k l : Fin 3) :
    D.Own (fun x _ => frameEntry D.frame i k l x) (128 * C.K ^ 3 * η) :=
  D.own_trace (D.entry_smooth i k l) D.size.1.le (D.connection i k l)

end PhysicalData

end Curvature.Aggregation
