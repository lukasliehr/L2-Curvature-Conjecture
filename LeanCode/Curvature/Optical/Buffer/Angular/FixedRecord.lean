import Curvature.Optical.Buffer.Angular.ScalarIncrements
import Curvature.Optical.Buffer.Angular.WholeIncrements

/-!
# The fixed input of an angular prefix

The first part of the conclusion of `st:a19-angular-symbol:global`. The physical bounds and the
increments of a prepared buffer with `h ≤ 1/(128·129)` supply every field of the fixed input. The
linear maps are `J_ν = d_ωN_ν ∘ (pr_ν) + ν ⊗ N_ν`. All constants are explicit functions of the
constants for the preparation.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Manifold Real
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Metric (closedBall)
open PhaseSlab (amplitude length₁ length₂ normalD normalH normalJ planeBasis roundH sectionArea)
open Sobolev (axis)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

/-! ### Constants -/

/-- The aperture of the preparation. The second value is used only when the choices admit no
prepared buffer. -/
def recordAngle (P : Preparation p₀) (I₀ : ℝ) : ℝ :=
  open Classical in if aperture P I₀ ∈ Ioc (0:ℝ) (1/2) then aperture P I₀ else 1/2

theorem recordAngle_mem (P : Preparation p₀) (I₀ : ℝ) : recordAngle P I₀ ∈ Ioc (0:ℝ) (1/2) := by
  unfold recordAngle
  split_ifs with h
  · exact h
  · norm_num

/-- The constant H of the fixed input. -/
def fixedH (P : Preparation p₀) (K E : ℝ) : ℝ := 3 + 2*K + E*(3 + K + 16*√P.par.Λ*P.R)

/-- The choices of the fixed input, for the constants `K` of the physical bounds, `E` of the
increments and `M` of the gradient of the cutoff. -/
def fixedChoices (P : Preparation p₀) (I₀ : ℝ) {K E : ℝ} (M : ℝ) (hK : 1 ≤ K) (hE : 1 ≤ E) :
    FixedChoices where
  I₀ := I₀
  Λ := P.par.Λ
  R := P.R
  ι := P.ι
  C₀ := K + 2
  CK := 4*K + E + M
  H := fixedH P K E
  cF := recordAngle P I₀
  one_le_H := by
    have h1 := P.R_pos
    have h2 : 0 ≤ E*(3 + K + 16*√P.par.Λ*P.R) := by positivity
    unfold fixedH
    linarith
  cF_mem := recordAngle_mem P I₀

/-- The slice gradient of the cutoff is bounded on all buffers of the preparation. -/
theorem cutoff_slice_gradient (P : Preparation p₀) : ∃ M : ℝ, 0 ≤ M ∧ ∀ {S h η I₀ : ℝ}
    (D : PreparedBuffer P S h η I₀), ∀ p : ℝ × Space, p.1 ∈ Icc 0 S →
      D.toOpticalSlab.gradLength (fun q => P.ι q.2) p ≤ M := by
  have hs : HasCompactSupport P.ι := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Space) (3*P.R)) fun x hx => by
      by_contra h
      exact hx (PreparedBuffer.cutoff_far P h)
  obtain ⟨M,hM⟩ := (P.ι_spec.1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hs.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨√P.par.Λ * M,by positivity,fun {S h η I₀} D p hp => ?_⟩
  let g : Space := D.slab.grad p fun q => P.ι q.2
  let ℓ := D.slab.length p g
  have hℓ : 0 ≤ ℓ := Real.sqrt_nonneg _
  have hΛ : 0 < P.par.Λ := zero_lt_one.trans_le D.one_le_Λ
  have h1 : ℓ ^ 2 = fderiv ℝ P.ι p.2 g := by
    refine (Real.sq_sqrt (PhaseSlab.slice_nonneg hp g)).trans ?_
    refine (D.slab.grad_pair hp (fun q => P.ι q.2) g).trans ?_
    rw [mvfderiv,mfderiv_eq_fderiv]
    rfl
  have h2 : ‖g‖ ≤ √P.par.Λ * ℓ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow,Real.sq_sqrt hΛ.le]
    have h3 := D.lower p.1 hp p.2 g
    have h4 : ℓ ^ 2 = D.slab.slice p g g := Real.sq_sqrt (PhaseSlab.slice_nonneg hp g)
    rw [h4]
    calc ‖g‖^2 = P.par.Λ * (P.par.Λ⁻¹ * ‖g‖^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hΛ.le
  have h5 : ℓ ^ 2 ≤ (√P.par.Λ * M) * ℓ := by
    calc ℓ ^ 2 = fderiv ℝ P.ι p.2 g := h1
      _ ≤ ‖fderiv ℝ P.ι p.2‖ * ‖g‖ :=
          (le_abs_self _).trans ((fderiv ℝ P.ι p.2).le_opNorm g)
      _ ≤ M * (√P.par.Λ * ℓ) := mul_le_mul (hM p.2) h2 (norm_nonneg _) hM0
      _ = _ := by ring
  change ℓ ≤ _
  by_contra h6
  have h7 : 0 < ℓ := (by positivity : 0 ≤ √P.par.Λ * M).trans_lt (not_le.mp h6)
  nlinarith [mul_pos h7 (sub_pos.mpr (not_le.mp h6))]

/-! ### The maps `J_ν` -/

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ)

theorem normalJ_continuous (ν : Sphere) :
    ContinuousOn (fun p => normalJ B.phase p ν) (Icc 0 S ×ˢ (univ : Set Space)) := by
  have h : ContinuousOn (fun p => ∑ k, ContinuousLinearMap.smulRightL ℝ Space Space
      (EuclideanSpace.proj k : Space →L[ℝ] ℝ) (B.normalColumn ν k p)) (Icc 0 S ×ˢ univ) :=
    continuousOn_finsetSum _ fun k _ => (ContinuousLinearMap.continuous _).comp_continuousOn
      (B.normalColumn_contDiff ν k).continuousOn
  refine h.congr fun p _ => ContinuousLinearMap.ext fun z => ?_
  rw [B.normalJ_columns,sum_apply]
  rfl

theorem normalD_length (h : B.Charts 2) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    length₁ (B.slab.slice p) (normalD B.phase p θ) ≤ 2 := by
  have hu (a : Fin 2) : B.G p θ (planeBasis θ a) (planeBasis θ a) ≤ 2 := by
    have h₁ := h.G_upper p.1 hp p.2 θ (planeBasis θ a)
    rwa [(planeBasis θ).orthonormal.1 a,one_pow,mul_one] at h₁
  refine Real.sqrt_le_iff.mpr ⟨zero_le_two,?_⟩
  rw [Fin.sum_univ_two]
  refine (add_le_add (hu 0) (hu 1)).trans_eq ?_
  norm_num

end BufferSlab

namespace PreparedBuffer

variable {P : Preparation p₀} {S h η I₀ : ℝ} (D : PreparedBuffer P S h η I₀)

include D in
theorem recordAngle_eq : recordAngle P I₀ = aperture P I₀ :=
  if_pos ⟨D.input.constants_pos.2.1,(min_le_left _ _).trans (by norm_num)⟩

theorem lapse_inv {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    0 < (D.b p θ)⁻¹ ∧ (D.b p θ)⁻¹ ≤ 2 := by
  have h1 : (2:ℝ)⁻¹ ≤ D.b p θ := (D.charts.b_mem p.1 hp p.2 θ).1
  have h2 : 0 < D.b p θ := by linarith
  exact ⟨inv_pos.mpr h2,(inv_le_comm₀ h2 two_pos).mpr h1⟩

theorem db_le {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    |D.b p θ - 1| ≤ 128*h ∧ ‖D.db p θ‖ ≤ 128*h := by
  have h2 := D.normalized.close p.1 hp p.2 θ
  have h3 := abs_nonneg (D.b (p.1,p.2) θ - 1)
  have h4 : 0 ≤ D.gramDefect (p.1,p.2) θ := D.gramDefect_nonneg _ _
  have h5 : 0 ≤ ‖D.db (p.1,p.2) θ‖ := ContinuousLinearMap.opNorm_nonneg _
  constructor
  · change |D.b (p.1,p.2) θ - 1| ≤ _
    linarith
  · change ‖D.db (p.1,p.2) θ‖ ≤ _
    linarith

variable {D} {K E M : ℝ} (H : D.PhysicalBounds K) (H' : D.IncrementBounds E)

/-! ### The amplitude -/

include H in
theorem PhysicalBounds.amplitude_sup {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    |amplitude D.phase p θ| ≤ 2*K*η := by
  have h1 := D.lapse_inv hp θ
  have h2 := H.tau_sup p hp θ
  change |(D.b p θ)⁻¹ * PhaseSlab.tau D.phase p θ| ≤ _
  rw [abs_mul,abs_of_pos h1.1]
  calc (D.b p θ)⁻¹ * |PhaseSlab.tau D.phase p θ| ≤ 2 * (K*η) :=
        mul_le_mul h1.2 h2 (abs_nonneg _) zero_le_two
    _ = _ := by ring

include H in
theorem PhysicalBounds.amplitude_own (θ : Sphere) :
    D.SliceBound θ (fun p => amplitude D.phase p θ) (2*K*η) := by
  refine ((H.tau_own θ).smul zero_le_two).mono (fun p hp => ?_) (le_of_eq (by ring))
  have h1 := D.lapse_inv hp θ
  change |(D.b p θ)⁻¹ * PhaseSlab.tau D.phase p θ| ≤ _
  rw [abs_mul,abs_mul,abs_of_pos h1.1,abs_two]
  exact mul_le_mul_of_nonneg_right h1.2 (abs_nonneg _)

variable (D) in
theorem amplitude_continuous (θ : Sphere) :
    ContinuousOn (fun p => amplitude D.phase p θ) (Icc 0 S ×ˢ (univ : Set Space)) :=
  ((D.lapse_smoothOn θ).continuousOn.inv₀ fun _ hp =>
    (inv_pos.mp (D.lapse_inv hp.1 θ).1).ne').mul (D.tau_smoothOn θ).continuousOn

include H H' in
/-- `c_ω - c_ν = b_ν⁻¹(τ_ω - τ_ν) + (b_ω⁻¹ - b_ν⁻¹)τ_ω`. -/
theorem amplitude_increment {θ ν : Sphere} (hd : ‖(θ:Space) - ν‖ ≤ aperture P I₀) :
    D.SliceBound θ (fun p => amplitude D.phase p θ - amplitude D.phase p ν)
      ((2*E + K*E)*η*‖(θ:Space) - ν‖) := by
  have hK : 0 ≤ K := zero_le_one.trans H.one_le
  have hE : 0 ≤ E := zero_le_one.trans H'.one_le
  have hη := H.η_mem
  have hn : 0 ≤ ‖(θ:Space) - ν‖ := norm_nonneg _
  have hq : 0 ≤ E*η*‖(θ:Space) - ν‖ := mul_nonneg (mul_nonneg hE hη.1.le) hn
  have hi (α : Sphere) : ContinuousOn (fun p => (D.b p α)⁻¹) (Icc 0 S ×ˢ (univ : Set Space)) :=
    (D.lapse_smoothOn α).continuousOn.inv₀ fun p hp =>
      (inv_pos.mp (D.lapse_inv hp.1 α).1).ne'
  have ht (α : Sphere) := (D.tau_smoothOn α).continuousOn
  have h1 : D.SliceBound θ (fun p => (D.b p ν)⁻¹ * (PhaseSlab.tau D.phase p θ -
      PhaseSlab.tau D.phase p ν)) (2 * (E*η*‖(θ:Space) - ν‖)) := by
    refine ((H'.tau θ ν hd).smul zero_le_two).mono (fun _ hp => ?_) le_rfl
    have h2 := D.lapse_inv hp ν
    rw [abs_mul,abs_mul,abs_of_pos h2.1,abs_two]
    exact mul_le_mul_of_nonneg_right h2.2 (abs_nonneg _)
  have h2 : D.SliceBound θ (fun p => ((D.b p θ)⁻¹ - (D.b p ν)⁻¹) * PhaseSlab.tau D.phase p θ)
      ((E*η*‖(θ:Space) - ν‖) * (K*η)) := by
    refine ((H.tau_own θ).smul hq).mono (fun p hp => ?_) le_rfl
    rw [abs_mul,abs_mul,abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_right (H'.lapse θ ν p hp) (abs_nonneg _)
  refine (h1.add ((hi ν).mul ((ht θ).sub (ht ν))) (((hi θ).sub (hi ν)).mul (ht θ)) h2
    (by positivity) (mul_nonneg hq (mul_nonneg hK hη.1.le))).mono
      (fun p _ => le_of_eq (congrArg abs ?_)) ?_
  · change (D.b p θ)⁻¹ * PhaseSlab.tau D.phase p θ - (D.b p ν)⁻¹ * PhaseSlab.tau D.phase p ν =
      (D.b p ν)⁻¹ * (PhaseSlab.tau D.phase p θ - PhaseSlab.tau D.phase p ν) +
        ((D.b p θ)⁻¹ - (D.b p ν)⁻¹) * PhaseSlab.tau D.phase p θ
    ring
  · have h3 : (E*η*‖(θ:Space) - ν‖) * (K*η) ≤ (E*η*‖(θ:Space) - ν‖) * (K*1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη.2 hK) hq
    linarith

theorem add_four {a b c d : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) (ha : a ≤ ENNReal.ofReal r)
    (hb : b ≤ ENNReal.ofReal r) (hc : c ≤ ENNReal.ofReal r) (hd : d ≤ ENNReal.ofReal r) :
    a + b + c + d ≤ ENNReal.ofReal (4*r) := by
  have h : ENNReal.ofReal (4*r) = ENNReal.ofReal r + ENNReal.ofReal r + ENNReal.ofReal r +
      ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_add hr hr,← ENNReal.ofReal_add (by linarith) hr,
      ← ENNReal.ofReal_add (by linarith) hr]
    exact congrArg ENNReal.ofReal (by ring)
  rw [h]
  exact add_le_add (add_le_add (add_le_add ha hb) hc) hd

include H in
theorem PhysicalBounds.turn_sections (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ) :
    eLpNorm (fun x => angularD (PhaseSlab.tau D.phase (t,x)) θ) 2 (sectionArea D.phase t v θ) ≤
      ENNReal.ofReal (K*η) :=
  (eLpNorm_norm fun x => angularD (PhaseSlab.tau D.phase (t,x)) θ).ge.trans (H.tau_turn θ t ht v)

include H H' in
/-- The input for the cut scalar weights. -/
theorem cut_input (hM : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S →
      D.toOpticalSlab.gradLength (fun q => P.ι q.2) p ≤ M) (hM0 : 0 ≤ M) (hh : h ≤ 1/(128*129)) :
    PhaseSlab.CutInput D.toOpticalSlab P.par.Λ P.ι (K + 2) (4*K + E + M) (recordAngle P I₀)
      η := by
  have hK := H.one_le
  have hE := H'.one_le
  have hη := H.η_mem
  have hKη : 0 ≤ K*η := mul_nonneg (zero_le_one.trans hK) hη.1.le
  exact
  { S_le := D.S_le
    lower := D.lower
    upper := D.upper
    lapse := D.lapse
    one_le_C₀ := by linarith
    one_le_CK := by linarith
    cF_mem := recordAngle_mem P I₀
    η_mem := hη
    ι_smooth := P.ι_spec.1
    ι_mem := P.ι_spec.2.1
    ι_support := ⟨3*P.R,fun x hx => by
      by_contra h1
      exact hx (cutoff_far P h1)⟩
    β_le := fun t ht x θ => (D.db_le (p := (t,x)) ht θ).1.trans (by linarith)
    db_le := fun t ht x θ => (D.db_le (p := (t,x)) ht θ).2.trans (by linarith)
    tau_le := fun t ht x θ => (H.tau_sup (t,x) ht θ).trans
      (mul_le_mul_of_nonneg_right (by linarith) hη.1.le)
    dι_le := fun t ht x => (hM (t,x) ht).trans (by linarith)
    section_le := fun θ t ht v => (add_four hKη (H.tau_own θ t ht v) (H.tau_grad θ t ht v)
      (H.turn_sections θ ht v) (H.b_grad θ t ht v)).trans (ENNReal.ofReal_le_ofReal (by
        have h1 : 0 ≤ (E + M)*η := mul_nonneg (by linarith) hη.1.le
        linarith))
    increment_le := fun θ ν hd t ht v => (H'.tau θ ν (hd.trans_eq D.recordAngle_eq) t ht v).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hη.1.le) (norm_nonneg _))) }

include H H' in
/-- The increment of `b⁻¹` on the sections in the inner region. -/
theorem lapse_inner {θ ν : Sphere} {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ) :
    eLpNorm (fun x => (innerRegion S P.R).indicator (fun p =>
      ‖(D.b p θ)⁻¹ - (D.b p ν)⁻¹‖ₑ) (t,x)) 2 (sectionArea D.phase t v θ) ≤
        ENNReal.ofReal (16*√P.par.Λ*P.R*E*η*‖(θ:Space) - ν‖) := by
  have hR := P.R_pos
  have hE : 0 ≤ E := zero_le_one.trans H'.one_le
  have hη := H.η_mem
  have h1 := BufferSlab.sliceBound_ball (θ := θ) D.charts (r := 2*P.R) (by positivity)
    (c := E*η*‖(θ:Space) - ν‖) (mul_nonneg (mul_nonneg hE hη.1.le) (norm_nonneg _))
    (f := (innerRegion S P.R).indicator fun p => (D.b p θ)⁻¹ - (D.b p ν)⁻¹) (fun p hp => ?_)
    (fun p hp => indicator_of_notMem (fun h2 => ?_) _)
  · refine (eLpNorm_mono_enorm fun x => ?_).trans ((h1 t ht v).trans_eq ?_)
    · rw [enorm_eq_self]
      by_cases hx : (t,x) ∈ innerRegion S P.R
      · rw [indicator_of_mem hx,indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact zero_le
    · congr 1
      ring
  · by_cases hx : p ∈ innerRegion S P.R
    · rw [indicator_of_mem hx]
      exact H'.lapse θ ν p hp
    · rw [indicator_of_notMem hx,abs_zero]
      exact mul_nonneg (mul_nonneg hE hη.1.le) (norm_nonneg _)
  · have h3 : ‖p.2‖ ≤ 2*P.R := by simpa using h2.2
    exact absurd hp (not_lt.mpr h3)

include H' in
/-- The linearized chord in the inner region. -/
theorem chord_inner {θ ν : Sphere} (hd : ‖(θ:Space) - ν‖ ≤ aperture P I₀) {t : ℝ}
    (ht : t ∈ Icc 0 S) (v : ℝ) : eLpNorm (fun x => (innerRegion S P.R).indicator (fun p =>
      ENNReal.ofReal (D.slab.length p (D.N p θ - D.N p ν - normalJ D.phase p ν ((θ:Space) - ν))))
        (t,x)) 2 (sectionArea D.phase t v θ) ≤ ENNReal.ofReal (E*η*‖(θ:Space) - ν‖^2) := by
  have hR := P.R_pos
  refine le_trans ?_ (H'.chord θ ν hd t ht v)
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict Metric.isClosed_closedBall.measurableSet]
  refine eLpNorm_mono_enorm fun x => ?_
  rw [enorm_eq_self]
  by_cases hx : (t,x) ∈ innerRegion S P.R
  · have h2 : x ∈ closedBall (0:Space) (3*P.R) :=
      Metric.closedBall_subset_closedBall (by linarith) hx.2
    rw [indicator_of_mem hx,indicator_of_mem h2]
    exact (Real.enorm_of_nonneg (Real.sqrt_nonneg _)).ge
  · rw [indicator_of_notMem hx]
    exact zero_le

include H H' in
theorem constants_le : 0 ≤ K ∧ 0 ≤ E ∧ 0 ≤ 16*√P.par.Λ*P.R*E := by
  have hR := P.R_pos
  have hE : 0 ≤ E := zero_le_one.trans H'.one_le
  exact ⟨zero_le_one.trans H.one_le,hE,by positivity⟩

/-- The fixed input of `st:fm136-5:fixed-input` on a prepared buffer. -/
def fixedInput (hM : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S →
      D.toOpticalSlab.gradLength (fun q => P.ι q.2) p ≤ M) (hM0 : 0 ≤ M) (hh : h ≤ 1/(128*129)) :
    FixedInput (fixedChoices P I₀ M H.one_le H'.one_le) S η where
  toBufferInput := D.input
  η_mem := H.η_mem
  cutoff := rfl
  cut := cut_input H H' hM hM0 hh
  amplitude_le t ht x θ := by
    obtain ⟨h1,h2,h3⟩ := constants_le H H'
    refine (H.amplitude_sup (p := (t,x)) ht θ).trans (mul_le_mul_of_nonneg_right ?_ H.η_mem.1.le)
    change 2*K ≤ 3 + 2*K + E*(3 + K + 16*√P.par.Λ*P.R)
    nlinarith [mul_nonneg h2 h1]
  amplitude_face θ := by
    obtain ⟨h1,h2,h3⟩ := constants_le H H'
    refine (((H.amplitude_own θ).face (D.amplitude_continuous θ)).mono (fun _ _ => le_rfl)
      (mul_le_mul_of_nonneg_right ?_ H.η_mem.1.le)).own
    change 2*K ≤ 3 + 2*K + E*(3 + K + 16*√P.par.Λ*P.R)
    nlinarith [mul_nonneg h2 h1]
  outside t ht x hx θ := by
    obtain ⟨h1,h2,h3⟩ := constants_le H H'
    have h4 := H.outside t ht x hx θ
    have h5 : 0 ≤ length₂ (D.slab.slice (t,x)) (normalH D.phase (t,x) θ) := Real.sqrt_nonneg _
    have h6 : 0 ≤ length₂ (.mul ℝ ℝ) (roundH (fun ν => (D.b (t,x) ν)⁻¹) θ) :=
      Real.sqrt_nonneg _
    have h7 : 0 ≤ length₁ (.mul ℝ ℝ) (angularD (fun ν => (D.b (t,x) ν)⁻¹) θ) :=
      Real.sqrt_nonneg _
    have h8 := D.normalD_length D.charts (p := (t,x)) ht θ
    have h9 : K + 2 ≤ 3 + 2*K + E*(3 + K + 16*√P.par.Λ*P.R) := by
      nlinarith [mul_nonneg h2 h1]
    have h10 : length₁ (.mul ℝ ℝ) (angularD (fun ν => (D.b (t,x) ν)⁻¹) θ) ≤ K + 2 := by linarith
    have h11 : length₂ (.mul ℝ ℝ) (roundH (fun ν => (D.b (t,x) ν)⁻¹) θ) ≤ K + 2 := by linarith
    have h12 : length₂ (D.slab.slice (t,x)) (normalH D.phase (t,x) θ) ≤ K + 2 := by linarith
    exact ⟨⟨h10.trans h9,h11.trans h9⟩,h8.trans ((by linarith : 2 ≤ K + 2).trans h9),
      h12.trans h9⟩
  chord t ht x θ ν := by
    obtain ⟨h1,h2,h3⟩ := constants_le H H'
    refine (D.charts.chord t ht x θ ν).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    change 2 ≤ 3 + 2*K + E*(3 + K + 16*√P.par.Λ*P.R)
    nlinarith [mul_nonneg h2 h1]
  J := fun ν p => normalJ D.phase p ν
  J_borel ν := (continuousOn_iff_continuous_restrict.mp (D.normalJ_continuous ν)).measurable
  J_le ν t ht x := by
    obtain ⟨h1,h2,h3⟩ := constants_le H H'
    refine (D.lengthJ_le (θ := ν) (p := (t,x)) D.charts ht).trans ?_
    have h4 : √5 ≤ 3 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    change √5 ≤ 3 + 2*K + E*(3 + K + 16*√P.par.Λ*P.R)
    nlinarith [mul_nonneg h2 h1]
  linearized θ ν δ hδ hd hF := PhaseSlab.OpticalSlab.secNorm_le fun t ht v => by
    obtain ⟨h1,h2,h3⟩ := constants_le H H'
    refine (chord_inner H' ((hd.trans hF).trans_eq D.recordAngle_eq) ht v).trans
      (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ H.η_mem.1.le)
      (pow_le_pow_left₀ (norm_nonneg _) hd 2) (sq_nonneg _)
        (mul_nonneg (zero_le_one.trans (fixedChoices P I₀ M H.one_le H'.one_le).one_le_H)
          H.η_mem.1.le)
    change E ≤ 3 + 2*K + E*(3 + K + 16*√P.par.Λ*P.R)
    nlinarith [mul_nonneg h2 h1]
  increments θ ν δ hδ hd hF := by
    obtain ⟨h1,h2,h3⟩ := constants_le H H'
    have hη := H.η_mem.1.le
    have hn := norm_nonneg ((θ:Space) - ν)
    have h4 : 0 ≤ (2*E + K*E)*η*‖(θ:Space) - ν‖ := by positivity
    refine (add_le_add (PhaseSlab.OpticalSlab.secNorm_le fun t ht v => lapse_inner H H' ht v)
      (amplitude_increment H H' ((hd.trans hF).trans_eq D.recordAngle_eq)).sec).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg h3 hη) hn) h4]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : (16*√P.par.Λ*P.R*E + (2*E + K*E)) * η * ‖(θ:Space) - ν‖ ≤
        (3 + 2*K + E*(3 + K + 16*√P.par.Λ*P.R)) * η * δ := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hη) hd hn (mul_nonneg ?_ hη)
      · nlinarith [mul_nonneg h2 h1]
      · nlinarith [mul_nonneg h2 h1]
    refine le_trans (le_of_eq ?_) h5
    ring

@[simp] theorem fixedInput_buffer (hM : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S →
      D.toOpticalSlab.gradLength (fun q => P.ι q.2) p ≤ M) (hM0 : 0 ≤ M) (hh : h ≤ 1/(128*129)) :
    (fixedInput H H' hM hM0 hh).toBufferInput = D.input := rfl

end PreparedBuffer
end Curvature.Optical.Buffer
