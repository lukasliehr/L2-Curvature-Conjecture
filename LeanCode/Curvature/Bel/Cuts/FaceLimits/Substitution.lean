import Curvature.Bel.Cuts.FaceLimits.Localization
import Curvature.Bel.Cuts.ChartLimit.Rescale
import Curvature.Bel.Cuts.ChartLimit

/-!
# Ambient substitution and first-coordinate rescaling

For `st:fd021-1:face-limits`, first change coordinates in the whole
regular chart. Then scale its first coordinate alone. The Jacobian of
the scaling cancels the reciprocal width in the strip derivative.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Bel.Cuts.Cutoff.Piece

variable {ι : Type*} [Fintype ι] {d : Data ι} {i : ι} (L : Piece d i)
    (C : Cutoff d) {c : ChartPoint → ℝ}

def amplitude (c : ChartPoint → ℝ) (p : ChartPoint) :=
  L.q (L.P.e p) * C.χ (L.P.e p) * c (L.P.e p) * |(fderiv ℝ L.P.e p).det|

def functions (j : ι) (p : ChartPoint) := d.f j (L.P.e p)

def compactSet := L.P.e.symm '' tsupport L.q

theorem compactSet_compact : IsCompact L.compactSet :=
  L.compact.image_of_continuousOn (L.P.e.continuousOn_symm.mono L.support)

theorem compactSet_sub : L.compactSet ⊆ L.P.e.source :=
  image_subset_iff.mpr fun _ hp => L.P.e.map_target (L.support hp)

theorem amplitude_zero (c : ChartPoint → ℝ) (p : ChartPoint) (hp : p ∈ L.P.e.source)
    (h : p ∉ L.compactSet) : L.amplitude C c p = 0 := by
  have he : L.P.e p ∉ tsupport L.q := fun h' => h ⟨_,h',L.P.e.left_inv hp⟩
  simp [amplitude,image_eq_zero_of_notMem_tsupport he]

theorem amplitude_continuous (hc : ContinuousOn c (d.W i)) :
    ContinuousOn (L.amplitude C c) L.P.e.source := by
  have hd := ContinuousLinearMap.continuous_det.comp_continuousOn
    (L.P.smooth.continuousOn_fderiv_of_isOpen L.P.e.open_source (by simp))
  exact (((L.continuous.comp_continuousOn L.P.e.continuousOn).mul
    (C.smooth.continuousOn.comp L.P.e.continuousOn
      (fun _ hx => L.P.target (L.P.e.map_source hx)))).mul
    (hc.comp L.P.e.continuousOn (fun _ hx => L.good (L.P.e.map_source hx)))).mul hd.abs

theorem amplitude_nonneg (hc : ∀ x ∈ d.W i, 0 ≤ c x) (p) (hp : p ∈ L.P.e.source) :
    0 ≤ L.amplitude C c p :=
  mul_nonneg (mul_nonneg (mul_nonneg (L.nonneg _) (C.nonneg _ (L.P.target (L.P.e.map_source hp))))
    (hc _ (L.good (L.P.e.map_source hp)))) (abs_nonneg _)

theorem functions_continuous (j : ι) : ContinuousOn (L.functions j) L.P.e.source :=
  (d.continuous j).comp L.P.e.continuousOn (fun _ hx => L.P.target (L.P.e.map_source hx))

theorem functions_differentiable (j : ι) (p) (hp : p ∈ L.P.e.source) (h : L.functions j p = 0) :
    DifferentiableAt ℝ (L.functions j) p := by
  have hw := d.nonpos j _ (L.P.target (L.P.e.map_source hp)) h.le
  exact ((d.smooth j).differentiableOn (by simp) _ hw).differentiableAt
    ((d.openW j).mem_nhds hw) |>.comp p
    (((L.P.smooth.differentiableOn (by simp)) p hp).differentiableAt
      (L.P.e.open_source.mem_nhds hp))

private def pulled (m : ℕ) (c : ChartPoint → ℝ) : ChartPoint → ℝ :=
  L.P.e.source.indicator (fun p =>
    |(fderiv ℝ L.P.e p).det| • C.term i m (fun x => L.q x * c x) (L.P.e p))

private theorem b_chart (hc : ContinuousOn c (d.W i)) (m : ℕ) :
    Integrable (L.pulled C m c) ∧
    C.b i m (fun x => L.q x * c x) = ∫ p, L.pulled C m c p := by
  letI : (volume : Measure ChartPoint).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let F := C.term i m (fun x => L.q x * c x)
  have ht (x : ChartPoint) (hx : x ∉ L.P.e.target) : F x = 0 := by
    have hz : L.q x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (L.support h)
    simp [F,term,hz]
  have hu (x : ChartPoint) (hx : x ∉ d.U) : F x = 0 := ht x (fun h => hx (L.P.target h))
  have hs := L.P.e.open_source.measurableSet
  have hv := (Bel.Cutoff.chart_substitution volume (L.P.smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
    hs Subset.rfl (fun _ => 0) F).2
  rw [L.P.e.image_source_eq_target] at hv
  have hi : IntegrableOn F L.P.e.target := (C.integrable_term i m (L.weight_continuous hc)).integrableOn
  refine ⟨(integrable_indicator_iff hs).mpr (hv.1.mp hi),?_⟩
  rw [pulled,integral_indicator hs]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hu).trans
    ((setIntegral_eq_integral_of_forall_compl_eq_zero ht).symm.trans hv.2)

open Classical in
theorem substitution (hc : ContinuousOn c (d.W i)) (m : ℕ) :
    C.b i m (fun x => L.q x * c x) = ∫ p,
      ChartLimit.integrand C.profile d.S i L.P.e.source (L.amplitude C c) L.functions m p := by
  obtain ⟨hi,hb⟩ := L.b_chart C hc m
  rw [hb, ChartLimit.integral_dilate d.S i m _ hi]
  refine integral_congr_ae (.of_forall fun p => ?_)
  let z := ChartLimit.stretch d.S i m p
  by_cases hz : z ∈ L.P.e.source
  · have he : d.f i (L.P.e z) = width d.S i m * p.1 := L.P.level z hz
    change width d.S i m * L.pulled C m c z = _
    rw [pulled, indicator_of_mem hz, ChartLimit.integrand,
      indicator_of_mem (show p ∈ ChartLimit.stretch d.S i m ⁻¹' L.P.e.source from hz)]
    simp only [term,multiplier,he,mul_div_cancel_left₀ _ (width_pos d.S i m).ne',
      factor,amplitude,functions,smul_eq_mul]
    have hw := (width_pos d.S i m).ne'
    field_simp
    ring
  · change width d.S i m * L.pulled C m c z = _
    rw [pulled, indicator_of_notMem hz,mul_zero, ChartLimit.integrand,
      indicator_of_notMem (show p ∉ ChartLimit.stretch d.S i m ⁻¹' L.P.e.source from hz)]

end Curvature.Bel.Cuts.Cutoff.Piece
