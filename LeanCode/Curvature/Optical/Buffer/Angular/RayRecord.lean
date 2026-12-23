import Curvature.Optical.Buffer.Angular.FixedRecord

/-!
# The fields for centre rays

For `st:a19-angular-symbol:global` and the record `RayBase`. The bounds for `χ`, `d` and `κ̄` in the
optical charts hold for every label, so they pass to the labels of the centre rays at time zero. The
remaining fields are section and face bounds. The last scalar estimate of a ray input is not part of
this record.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Manifold Real
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (planeBasis)

/-- A bound for the time norms on all curves of the optical charts at the angle ν is a bound for
`L^∞_z L²_t` along the centre rays. -/
theorem BufferSlab.Charts.areaQ_le {S Λ C : ℝ} {B : BufferSlab S Λ} (h : B.Charts C) (ν : Sphere)
    {F : ℝ × Space → ℝ≥0∞} {E : ℝ≥0∞} (hF : ∀ (f : Face), f.θ = ν → ∀ y : EuclideanSpace ℝ (Fin 2),
      timeSquare S (F ∘ f.chart B) y ≤ E) : B.areaQ ν F ≤ E := by
  rw [BufferSlab.areaQ,BufferSlab.rayMixed,eLpNorm_exponent_top]
  refine essSup_le_of_ae_le _ ?_
  obtain ⟨-,h1⟩ := B.rayMeasure_compl (ν := ν)
  filter_upwards [show ∀ᵐ z ∂B.rayMeasure ν, z ∈ B.rayLabels ν from h1] with z hz
  rw [h.rayLabels_eq (planeBasis ν)] at hz
  obtain ⟨w,rfl⟩ := hz
  rw [enorm_eq_self]
  have h2 := hF ⟨w.1,ν,planeBasis ν⟩ rfl w.2
  rw [timeSquare_eq] at h2
  refine le_trans (le_of_eq ?_) h2
  refine congrArg (fun g : ℝ → ℝ≥0∞ => eLpNorm g 2 (volume.restrict (Icc 0 S))) (funext fun t => ?_)
  exact congrArg F (h.rayPoint_chart (planeBasis ν) t w)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

/-- The choices of the ray input. -/
def rayChoices (P : Preparation p₀) (I₀ : ℝ) {K E : ℝ} (M : ℝ) (hK : 1 ≤ K) (hE : 1 ≤ E) {Cexc : ℝ}
    (hC : 1 ≤ Cexc) : RayChoices where
  toFixedChoices := fixedChoices P I₀ M hK hE
  Hray := 128*K + E
  Cexc := Cexc
  one_le_Hray := by linarith
  one_le_Cexc := hC

namespace PreparedBuffer

variable {P : Preparation p₀} {S h η I₀ : ℝ} {D : PreparedBuffer P S h η I₀} {K E M : ℝ}
    (H : D.PhysicalBounds K) (H' : D.IncrementBounds E)

include H in
/-- The coefficients along the centre rays. -/
theorem PhysicalBounds.ray_areas (ν : Sphere) :
    D.areaQ ν (fun p => ‖D.formLength p (D.chi ν p)‖ₑ) ≤ ENNReal.ofReal (K*η) ∧
      D.areaQ ν (fun p => ‖D.dScalar ν p‖ₑ) ≤ ENNReal.ofReal (K*η) ∧
        D.areaQ ν (fun p => ‖D.covLength p (D.kappaBar ν p)‖ₑ) ≤ ENNReal.ofReal (K*η) := by
  have h1 (f : Face) (i : Fin 4) {F : ℝ × Space → ℝ≥0∞} (hF : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S →
      F p = f.rayFields D.toBufferSlab i p) (y : EuclideanSpace ℝ (Fin 2)) :
      timeSquare S (F ∘ f.chart D.toBufferSlab) y ≤ ENNReal.ofReal (K*η) := by
    refine le_trans (le_of_eq ?_) (H.rays f i y)
    rw [timeSquare_eq,timeSquare_eq]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hF _ ht
  refine ⟨D.charts.areaQ_le ν fun f hf => h1 f 0 fun p hp => ?_,
    D.charts.areaQ_le ν fun f hf => h1 f 1 fun p hp => ?_,
    D.charts.areaQ_le ν fun f hf => h1 f 2 fun p hp => ?_⟩
  · subst hf
    have hl := D.phase.laws (p := p) hp (mem_univ f.θ)
    rw [BufferSlab.formLength,Real.enorm_of_nonneg (PhaseSlab.size_nonneg _ _)]
    exact congrArg ENNReal.ofReal
      (FixedFace.size_two_screen hp (mem_univ f.θ) hl.chi_proj_left hl.chi_proj_right)
  · subst hf
    exact Real.enorm_eq_ofReal_abs _
  · subst hf
    have hl := D.phase.laws (p := p) hp (mem_univ f.θ)
    rw [BufferSlab.covLength,Real.enorm_of_nonneg (PhaseSlab.size_nonneg _ _)]
    exact congrArg ENNReal.ofReal (FixedFace.size_one_screen hp (mem_univ f.θ) hl.U_proj)

/-- The continuous majorant of the increment of `d_ω`. -/
def scalarMajorant (D : PreparedBuffer P S h η I₀) (p : ℝ × Space) : ℝ :=
  4 * D.formLength p (D.second p) + D.toOpticalSlab.gradLength (fun q => Real.log (D.slab.n q)) p

theorem scalarMajorant_continuous (D : PreparedBuffer P S h η I₀) :
    ContinuousOn D.scalarMajorant (Icc 0 S ×ˢ (univ : Set Space)) :=
  (continuousOn_const.mul (D.second_length_continuous D.frame)).add
    (D.gradLength_continuous D.log_contDiff)

theorem scalarMajorant_nonneg (D : PreparedBuffer P S h η I₀) (p : ℝ × Space) :
    0 ≤ D.scalarMajorant p :=
  add_nonneg (mul_nonneg (by norm_num) (PhaseSlab.size_nonneg _ _)) (Real.sqrt_nonneg _)

theorem scalar_increment_le (D : PreparedBuffer P S h η I₀) (θ ν : Sphere) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S) : |D.dScalar θ p - D.dScalar ν p| ≤
      |2 * ‖(θ:Space) - ν‖ * D.scalarMajorant p| := by
  have h1 : D.slab.length p (D.N p θ - D.N p ν) ≤ 2 * ‖(θ:Space) - ν‖ :=
    D.charts.chord p.1 hp p.2 θ ν
  refine (D.dScalar_increment_le hp D.frame θ ν).trans (le_trans ?_ (le_abs_self _))
  rw [mul_comm (2 * ‖(θ:Space) - ν‖)]
  exact mul_le_mul_of_nonneg_left h1 (D.scalarMajorant_nonneg p)

include H in
theorem PhysicalBounds.majorant_own (θ : Sphere) : D.SliceBound θ D.scalarMajorant (5*K*η) := by
  have hKη : 0 ≤ K*η := mul_nonneg (zero_le_one.trans H.one_le) H.η_mem.1.le
  refine (((H.second_own θ).smul (a := 4) (by norm_num)).add
    (continuousOn_const.mul (D.second_length_continuous D.frame))
    (D.gradLength_continuous D.log_contDiff) (H.accel θ) (by positivity) hKη).mono
      (fun p _ => le_rfl) (le_of_eq (by ring))

include H in
/-- The increment of `d_ω` on sections. Its majorant is continuous on the slab. -/
theorem PhysicalBounds.scalar_increment (θ ν : Sphere) : D.SliceBound θ
    (fun p => 2 * ‖(θ:Space) - ν‖ * D.scalarMajorant p) (10*K*η*‖(θ:Space) - ν‖) :=
  ((H.majorant_own θ).smul (a := 2 * ‖(θ:Space) - ν‖) (by positivity)).mono (fun _ _ => le_rfl)
    (le_of_eq (by ring))

include H in
theorem ray_constant {r : ℝ} (hr : r ≤ 128*K + E) : r*η ≤ (128*K + E)*η :=
  mul_le_mul_of_nonneg_right hr H.η_mem.1.le

/-- All fields of a ray input on a prepared buffer except the last scalar estimate. -/
def rayBase (hM : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S →
      D.toOpticalSlab.gradLength (fun q => P.ι q.2) p ≤ M) (hM0 : 0 ≤ M) (hh : h ≤ 1/(128*129))
      {Cexc : ℝ} (hC : 1 ≤ Cexc) :
    RayBase (rayChoices P I₀ M H.one_le H'.one_le hC) S η where
  toFixedInput := fixedInput H H' hM hM0 hh
  ray_le ν := by
    obtain ⟨h1,h2,h3⟩ := H.ray_areas ν
    have hKη : 0 ≤ K*η := mul_nonneg (zero_le_one.trans H.one_le) H.η_mem.1.le
    refine (add_le_add (add_le_add h1 h2) h3).trans ?_
    rw [← ENNReal.ofReal_add hKη hKη,← ENNReal.ofReal_add (by linarith) hKη]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (ray_constant H (r := 3*K) ?_))
    · ring
    · linarith [H.one_le,H'.one_le]
  db_small t ht x θ := by
    refine (D.db_le (p := (t,x)) ht θ).2.trans (le_trans ?_ (ray_constant H (r := 128*K) ?_))
    · linarith [H.chart_le]
    · linarith [H.one_le,H'.one_le]
  chi_increment θ ν δ hd hF := by
    refine ((H'.shear θ ν ((hd.trans hF).trans_eq D.recordAngle_eq)).mono (fun _ _ => le_rfl)
      ?_).own
    refine mul_le_mul (ray_constant H ?_) hd (norm_nonneg _)
      (mul_nonneg (zero_le_one.trans (rayChoices P I₀ M H.one_le H'.one_le hC).one_le_Hray)
        H.η_mem.1.le)
    linarith [H.one_le,H'.one_le]
  d_increment θ ν δ hd hF := by
    refine (((H.scalar_increment θ ν).face (continuousOn_const.mul
      D.scalarMajorant_continuous)).mono (fun p hp => D.scalar_increment_le θ ν hp) ?_).own
    refine mul_le_mul (ray_constant H ?_) hd (norm_nonneg _)
      (mul_nonneg (zero_le_one.trans (rayChoices P I₀ M H.one_le H'.one_le hC).one_le_Hray)
        H.η_mem.1.le)
    linarith [H.one_le,H'.one_le]
  chi_own θ := (((H.shear_own θ).face (D.chi_length_continuous D.frame θ)).mono
    (fun _ _ => le_rfl) (ray_constant H (by linarith [H.one_le,H'.one_le]))).own
  second_own θ := (((H.second_own θ).face (D.second_length_continuous D.frame)).mono
    (fun _ _ => le_rfl) (ray_constant H (by linarith [H.one_le,H'.one_le]))).own
  lapse_own θ := (((H.accel θ).face (D.gradLength_continuous D.log_contDiff)).mono
    (fun _ _ => le_rfl) (ray_constant H (by linarith [H.one_le,H'.one_le]))).own
  b_section θ := ((H.b_grad θ).mono (fun _ _ => le_rfl)
    (ray_constant H (by linarith [H.one_le,H'.one_le]))).sec

end PreparedBuffer
end Curvature.Optical.Buffer
