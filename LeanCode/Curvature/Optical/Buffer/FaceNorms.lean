import Curvature.Optical.Buffer.Distance
import Curvature.Optical.Buffer.FaceChart
import Curvature.Sharp.Frame.Density

/-!
# Mixed norms on one face

For `st:fd093-1:face-chart`. With the chart constant A, Cauchy--Schwarz on `[0,S]` for `S ≤ 1` and
`A⁻² ≤ J_t ≤ A²` give `‖F‖_{2,1} ≤ A‖F‖₂`, `‖F‖_{L²(P_t)} ≤ A‖F‖_𝒯` and `‖F‖₂ ≤ A‖F‖_𝒯`. A second
chart with time vector `nL` has the same trajectories, so only its initial density enters. The
Lipschitz bound of the labels encloses `P_t ∩ B_ℓ` in a disc of radius `A√Λℓ`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer.Face

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label label_fst label_norm)
open Sharp (X time slab)

/-- Cauchy--Schwarz against 1 on a time interval of length at most one. -/
theorem square_integral_le {S : ℝ} (hS : S ≤ 1) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t, g t ∂time S) ^ (2:ℝ) ≤ ∫⁻ t, g t ^ (2:ℝ) ∂time S := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := time S)
    (by norm_num) hg.aestronglyMeasurable
  have h2 : time S univ ^ (1/(1:ℝ≥0∞).toReal - 1/(2:ℝ≥0∞).toReal) ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ (by norm_num)
    rw [time,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
    exact ENNReal.ofReal_le_one.mpr hS
  have h3 : ∫⁻ t, g t ∂time S ≤ (∫⁻ t, g t ^ (2:ℝ) ∂time S) ^ (1/2:ℝ) := by
    rw [power_two]
    refine le_trans ?_ (h1.trans (mul_le_of_le_one_right' h2))
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp only [enorm_eq_self,le_refl]
  refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans ?_
  rw [← ENNReal.rpow_mul]
  norm_num

theorem root_le {a x y : ℝ≥0∞} (h : x ≤ a ^ (2:ℝ) * y) : x ^ (1/2:ℝ) ≤ a * y ^ (1/2:ℝ) := by
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul]
  norm_num

theorem square_finite (A : ℝ) : ENNReal.ofReal A ^ (2:ℝ) ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top

variable (f : Face) {S Λ A : ℝ} {B : BufferSlab S Λ} {t : ℝ} {F : ℝ × Space → ℝ≥0∞}

theorem sheet_measurable : MeasurableSet (f.sheet B) :=
  PhaseSlab.sheet_measurable B.phase (mem_univ _) f.v

theorem indicator_measurable (hF : Measurable ((f.sheet B).restrict F)) :
    Measurable ((f.sheet B).indicator F) := by
  refine measurable_of_restrict_of_restrict_compl (f.sheet_measurable (B := B)) ?_ ?_
  · convert hF using 1
    exact funext fun x => indicator_of_mem x.property F
  · convert measurable_const (a := (0:ℝ≥0∞)) using 1
    exact funext fun x => indicator_of_notMem x.property F

variable (h : B.Charts A)
include h

theorem indicator_chart {z : ℝ × X} (hz : z.1 ∈ Icc 0 S) :
    (f.sheet B).indicator F (f.chart B z) = F (f.chart B z) :=
  indicator_of_mem (show f.chart B z ∈ f.sheet B from ⟨hz,f.point_mem h hz z.2⟩) F

/-- A Borel magnitude on the face is a Borel function in the optical chart. -/
theorem exists_pullback (hF : Measurable ((f.sheet B).restrict F)) :
    ∃ G : ℝ × X → ℝ≥0∞, Measurable G ∧ ∀ t ∈ Icc 0 S, ∀ y, G (t,y) = F (f.chart B (t,y)) := by
  let q : ℝ × X → ℝ × X := fun z => ((projIcc 0 S B.pos.le z.1).val,z.2)
  have hq : ∀ z, q z ∈ Icc 0 S ×ˢ (univ : Set X) := fun z =>
    ⟨(projIcc 0 S B.pos.le z.1).property,mem_univ _⟩
  have hc : Continuous fun z => f.chart B (q z) :=
    (f.chart_diffeo h).1.continuousOn.comp_continuous
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
        continuous_snd) hq
  refine ⟨fun z => (f.sheet B).indicator F (f.chart B (q z)),
    (f.indicator_measurable hF).comp hc.measurable,fun t ht y => ?_⟩
  have he : q (t,y) = (t,y) := by
    change ((projIcc 0 S B.pos.le t).val,y) = (t,y)
    rw [projIcc_of_mem B.pos.le ht]
  change (f.sheet B).indicator F (f.chart B (q (t,y))) = _
  rw [he,f.indicator_chart h ht]

/-- The norm on a section in the optical chart. -/
theorem sectionNorm_eq (hF : Measurable ((f.sheet B).restrict F)) (ht : t ∈ Icc 0 S) :
    f.sectionNorm B F t = (∫⁻ y, ENNReal.ofReal (f.density B (t,y)) *
      F (f.chart B (t,y)) ^ (2:ℝ)) ^ (1/2:ℝ) := by
  have h1 : (fun x => F (t,x)) =ᵐ[f.area B t] fun x => (f.sheet B).indicator F (t,x) := by
    refine mem_of_superset (compl_mem_ae_iff.mpr
      (PhaseSlab.sectionArea_compl B.phase t f.v f.θ)) fun x hx => ?_
    exact (indicator_of_mem (show (t,x) ∈ f.sheet B from ⟨ht,not_not.mp hx⟩) F).symm
  have h2 : Measurable fun x => (f.sheet B).indicator F (t,x) ^ (2:ℝ) :=
    ((f.indicator_measurable hF).comp measurable_prodMk_left).pow_const _
  rw [sectionNorm,eLpNorm_congr_ae h1,← power_two,f.lintegral_area h ht h2]
  refine congrArg (· ^ (1/2:ℝ)) (lintegral_congr fun y => ?_)
  exact congrArg (fun c : ℝ≥0∞ => _ * c ^ (2:ℝ)) (f.indicator_chart (z := (t,y)) h ht)

/-- The bulk norm in the optical chart. -/
theorem norm₂_eq (hF : Measurable ((f.sheet B).restrict F)) :
    f.norm₂ B F = (∫⁻ t in Icc 0 S, ∫⁻ y, ENNReal.ofReal (f.density B (t,y)) *
      F (f.chart B (t,y)) ^ (2:ℝ)) ^ (1/2:ℝ) := by
  have h1 : F =ᵐ[f.measure B] (f.sheet B).indicator F :=
    (PhaseSlab.face_ae B.phase (mem_univ f.θ) f.v).mono fun p hp => (indicator_of_mem hp F).symm
  rw [norm₂,eLpNorm_congr_ae h1,← power_two,
    f.lintegral_measure h ((f.indicator_measurable hF).pow_const _)]
  refine congrArg (· ^ (1/2:ℝ)) (setLIntegral_congr_fun measurableSet_Icc fun t ht =>
    lintegral_congr fun y => ?_)
  exact congrArg (fun c : ℝ≥0∞ => _ * c ^ (2:ℝ)) (f.indicator_chart (z := (t,y)) h ht)

/-- `‖F‖_{2,1} ≤ A‖F‖₂`. -/
theorem norm₂₁_le (hF : Measurable ((f.sheet B).restrict F)) :
    f.norm₂₁ B F ≤ ENNReal.ofReal A * f.norm₂ B F := by
  obtain ⟨G,hG,he⟩ := f.exists_pullback h hF
  have hA : 0 < A := zero_lt_one.trans_le h.one_le
  have h1 (y : X) : ∫⁻ t, F (f.chart B (t,y)) ∂time S = ∫⁻ t, G (t,y) ∂time S :=
    setLIntegral_congr_fun measurableSet_Icc fun t ht => (he t ht y).symm
  have h2 : ∫⁻ y, (∫⁻ t, F (f.chart B (t,y)) ∂time S) ^ (2:ℝ) ≤ ENNReal.ofReal A ^ (2:ℝ) *
      ∫⁻ t in Icc 0 S, ∫⁻ y, ENNReal.ofReal (f.density B (t,y)) *
        F (f.chart B (t,y)) ^ (2:ℝ) := by
    calc _ ≤ ∫⁻ y, ∫⁻ t, G (t,y) ^ (2:ℝ) ∂time S := lintegral_mono fun y => by
          rw [h1]
          exact square_integral_le B.S_le (hG.comp measurable_prodMk_right)
      _ = ∫⁻ t, (∫⁻ y : X, G (t,y) ^ (2:ℝ)) ∂time S :=
          lintegral_lintegral_swap ((hG.comp measurable_swap).pow_const _).aemeasurable
      _ ≤ ∫⁻ t in Icc 0 S, ENNReal.ofReal A ^ (2:ℝ) *
          ∫⁻ y, ENNReal.ofReal (f.density B (t,y)) * F (f.chart B (t,y)) ^ (2:ℝ) := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          rw [← lintegral_const_mul' _ _ (square_finite A)]
          refine lintegral_mono fun y => ?_
          change G (t,y) ^ (2:ℝ) ≤ _
          rw [he t ht y,← mul_assoc]
          refine le_mul_of_one_le_left' ?_
          rw [ENNReal.ofReal_rpow_of_pos hA,← ENNReal.ofReal_mul (by positivity),
            ENNReal.one_le_ofReal,Real.rpow_two]
          have h3 := mul_le_mul_of_nonneg_left (f.density_bounds h ht y).1 (sq_nonneg A)
          rwa [mul_inv_cancel₀ (by positivity)] at h3
      _ = _ := lintegral_const_mul' _ _ (square_finite A)
  rw [norm₂₁,f.norm₂_eq h hF]
  exact root_le h2

omit h in
/-- On a ray the essential supremum bounds every value. -/
theorem le_timeSup {Z : ℝ × X → ℝ × Space} {y : X}
    (hc : ContinuousOn (fun t => F (Z (t,y))) (Icc 0 S)) (hS : 0 < S) (ht : t ∈ Icc 0 S) :
    F (Z (t,y)) ≤ timeSup S (F ∘ Z) y := by
  change _ ≤ essSup (fun t => F (Z (t,y))) (time S)
  rw [Sharp.Frame.time_essSup hS hc]
  exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) => F (Z (t,y))) t ht

theorem section_integral_le (hc : ∀ y, ContinuousOn (fun t => F (f.chart B (t,y))) (Icc 0 S))
    (ht : t ∈ Icc 0 S) :
    ∫⁻ y, ENNReal.ofReal (f.density B (t,y)) * F (f.chart B (t,y)) ^ (2:ℝ) ≤
      ENNReal.ofReal A ^ (2:ℝ) * ∫⁻ y, timeSup S (F ∘ f.chart B) y ^ (2:ℝ) := by
  have hA : 0 < A := zero_lt_one.trans_le h.one_le
  rw [← lintegral_const_mul' _ _ (square_finite A)]
  refine lintegral_mono fun y => mul_le_mul' ?_
    (ENNReal.rpow_le_rpow (le_timeSup (hc y) B.pos ht) (by norm_num))
  rw [ENNReal.ofReal_rpow_of_pos hA,Real.rpow_two]
  exact ENNReal.ofReal_le_ofReal (f.density_bounds h ht y).2

/-- `‖F‖_{L²(P_t)} ≤ A‖F‖_𝒯` on every section. -/
theorem sectionNorm_le (hF : Measurable ((f.sheet B).restrict F))
    (hc : ∀ y, ContinuousOn (fun t => F (f.chart B (t,y))) (Icc 0 S)) (ht : t ∈ Icc 0 S) :
    f.sectionNorm B F t ≤ ENNReal.ofReal A * f.normT B F := by
  rw [f.sectionNorm_eq h hF ht]
  exact root_le (f.section_integral_le h hc ht)

/-- `‖F‖₂ ≤ A‖F‖_𝒯`. -/
theorem norm₂_le (hF : Measurable ((f.sheet B).restrict F))
    (hc : ∀ y, ContinuousOn (fun t => F (f.chart B (t,y))) (Icc 0 S)) :
    f.norm₂ B F ≤ ENNReal.ofReal A * f.normT B F := by
  rw [f.norm₂_eq h hF]
  have h1 : ∫⁻ t in Icc 0 S, ∫⁻ y, ENNReal.ofReal (f.density B (t,y)) *
      F (f.chart B (t,y)) ^ (2:ℝ) ≤
        ENNReal.ofReal A ^ (2:ℝ) * ∫⁻ y, timeSup S (F ∘ f.chart B) y ^ (2:ℝ) := by
    refine (setLIntegral_mono' measurableSet_Icc fun t ht => f.section_integral_le h hc ht).trans ?_
    rw [setLIntegral_const,Real.volume_Icc,sub_zero]
    exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr B.S_le)
  exact root_le h1

end Curvature.Optical.Buffer.Face
