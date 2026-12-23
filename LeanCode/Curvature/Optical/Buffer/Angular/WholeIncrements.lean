import Curvature.Optical.Buffer.Angular.LinearChord
import Curvature.Optical.Buffer.Angular.PhysicalBounds
import Curvature.Optical.Buffer.AngularCap

/-!
# Increments on whole sections and faces

Step 2 of `st:a19-angular-symbol:global`. The comparison on a fixed target section covers the ball
of radius `3R`, which contains the support of the cutoff. Off the inner region the exterior estimate
for the null second form is used. The two parts are added with the cutoff, once on sections for `τ`
and once on faces for `χ`.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Manifold Real
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Metric (closedBall)
open PhaseSlab (face normalJ sectionArea)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

/-- The constant of the increments, for the constant `K` of the physical bounds. -/
def incrementConst (P : Preparation p₀) (I₀ K : ℝ) : ℝ :=
  (7*|freezeConst 2 P.par.Λ I₀ P.R| + 1024) * K

theorem one_le_incrementConst (P : Preparation p₀) (I₀ : ℝ) {K : ℝ} (hK : 1 ≤ K) :
    1 ≤ incrementConst P I₀ K := by
  have h := abs_nonneg (freezeConst 2 P.par.Λ I₀ P.R)
  unfold incrementConst
  nlinarith

/-- The increments of a prepared buffer between two angles at distance at most `c_F`, with the
section and face norms at the first angle. -/
structure PreparedBuffer.IncrementBounds {P : Preparation p₀} {S h η I₀ : ℝ}
    (D : PreparedBuffer P S h η I₀) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  tau : ∀ θ ν : Sphere, ‖(θ:Space) - ν‖ ≤ aperture P I₀ →
    D.SliceBound θ (fun p => PhaseSlab.tau D.phase p θ - PhaseSlab.tau D.phase p ν)
      (K*η*‖(θ:Space) - ν‖)
  shear : ∀ θ ν : Sphere, ‖(θ:Space) - ν‖ ≤ aperture P I₀ →
    D.FaceBound θ (fun p => PhaseSlab.size D.slab p
      (two ((D.phase.jet p θ).chi - (D.phase.jet p ν).chi))) (K*η*‖(θ:Space) - ν‖)
  chord : ∀ θ ν : Sphere, ‖(θ:Space) - ν‖ ≤ aperture P I₀ → ∀ t ∈ Icc 0 S, ∀ v,
    eLpNorm (fun x => D.slab.length (t,x) (D.N (t,x) θ - D.N (t,x) ν -
        normalJ D.phase (t,x) ν ((θ:Space) - ν))) 2
      ((sectionArea D.phase t v θ).restrict (closedBall 0 (3*P.R))) ≤
        ENNReal.ofReal (K*η*‖(θ:Space) - ν‖^2)
  lapse : ∀ θ ν : Sphere, ∀ p : ℝ × Space, p.1 ∈ Icc 0 S →
    |(D.b p θ)⁻¹ - (D.b p ν)⁻¹| ≤ K*η*‖(θ:Space) - ν‖

namespace PreparedBuffer

variable {P : Preparation p₀} {S h η I₀ : ℝ} (D : PreparedBuffer P S h η I₀)

theorem restrict_mono {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} {f g : α → ℝ}
    {E : ℝ≥0∞} (hs : MeasurableSet s) (hf : ∀ᵐ x ∂μ, x ∈ s → |f x| ≤ |g x|)
    (h0 : ∀ᵐ x ∂μ, x ∉ s → f x = 0) (h : eLpNorm g 2 (μ.restrict s) ≤ E) : eLpNorm f 2 μ ≤ E := by
  have h3 : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖s.indicator g x‖ := by
    filter_upwards [hf,h0] with x h1 h2
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact h1 hx
    · rw [h2 hx,norm_zero]
      exact norm_nonneg _
  exact (eLpNorm_mono_ae h3).trans ((eLpNorm_indicator_eq_eLpNorm_restrict hs).trans_le h)

variable (P) in
theorem cutoff_far {x : Space} (hx : x ∉ closedBall (0:Space) (3*P.R)) : P.ι x = 0 := by
  have hR := P.R_pos
  have h1 : 3*P.R < ‖x‖ := by simpa using hx
  exact P.ι_spec.2.2.2.2 x (by linarith)

variable (P) in
theorem cutoff_abs (x : Space) (a : ℝ) : |P.ι x * a| ≤ |a| := by
  have h := P.ι_spec.2.1 x
  rw [abs_mul,abs_of_nonneg h.1]
  exact mul_le_of_le_one_left (abs_nonneg a) h.2

variable {D} {K : ℝ} {θ ν : Sphere}

/-- The increment of `χ` on a whole face. -/
theorem PhysicalBounds.shear_increment (H : D.PhysicalBounds K)
    (hd : ‖(θ:Space) - ν‖ ≤ aperture P I₀) : D.FaceBound θ (fun p => PhaseSlab.size D.slab p
      (two ((D.phase.jet p θ).chi - (D.phase.jet p ν).chi)))
        (incrementConst P I₀ K * η * ‖(θ:Space) - ν‖) := by
  let s : ℝ × Space → ℝ := fun p => PhaseSlab.size D.slab p
    (two ((D.phase.jet p θ).chi - (D.phase.jet p ν).chi))
  have hs : ContinuousOn s (Icc 0 S ×ˢ univ) := D.shear_size_continuous D.frame θ ν
  have hι : Continuous fun p : ℝ × Space => P.ι p.2 := P.ι_spec.1.continuous.comp continuous_snd
  have hE : 0 ≤ K*η := mul_nonneg (zero_le_one.trans H.one_le) H.η_mem.1.le
  have hn : 0 ≤ ‖(θ:Space) - ν‖ := norm_nonneg _
  have h1 : D.FaceBound θ (fun p => P.ι p.2 * s p)
      (|freezeConst 2 P.par.Λ I₀ P.R| * ‖(θ:Space) - ν‖ * (2*(K*η))) := fun v => by
    have hM : ∀ α ∈ shortArc θ ν, ∀ r,
        eLpNorm (gradSize D.toBufferSlab (D.nullArray D.frame) α) 2 ((face D.phase r α).restrict
            (Icc 0 S ×ˢ closedBall 0 (radiusTwo 2 P.par.Λ P.R))) +
          eLpNorm (angleSize (D.nullArray D.frame) α) 2 ((face D.phase r α).restrict
            (Icc 0 S ×ˢ closedBall 0 (radiusTwo 2 P.par.Λ P.R))) ≤
        ENNReal.ofReal (2*(K*η)) := fun α _ r => by
      rw [two_mul,ENNReal.ofReal_add hE hE]
      refine add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_)
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_)
      · rw [D.nullArray_grad D.frame]
        exact H.shear_grad α r
      · refine (eLpNorm_mono_ae ?_).trans (H.shear_turn α r)
        filter_upwards [BufferSlab.face_slab r α] with q hq
        refine (Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)).trans_le ?_
        exact (D.nullArray_angle D.frame hq.1 α).trans (le_abs_self _)
    have h2 := (BufferInput.freezing_face (Q := D.input) (D.nullArray_slab D.frame) hd hM v).2
    refine restrict_mono (g := fun p => ‖D.nullArray D.frame p θ - D.nullArray D.frame p ν‖)
      (measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet) ?_ ?_
      ((eLpNorm_norm _).trans_le (h2.trans ?_))
    · filter_upwards [BufferSlab.face_slab v θ] with p hp _
      refine (cutoff_abs P p.2 _).trans (le_of_eq (congrArg abs ?_))
      rw [EuclideanSpace.norm_eq]
      refine (D.shear_size D.frame θ ν hp.1).trans (congrArg Real.sqrt ?_)
      exact Finset.sum_congr rfl fun i _ => (sq_abs _).symm
    · filter_upwards [BufferSlab.face_slab v θ] with p hp h3
      rw [cutoff_far P fun h4 => h3 ⟨hp.1,h4⟩,zero_mul]
    · rw [← ENNReal.ofReal_mul' (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hn) (by positivity))
  have h2 := h1.add ((hι.continuousOn).mul hs) ((continuousOn_const.sub hι.continuousOn).mul hs)
    (H.exterior_face θ ν) (by positivity) (by positivity)
  refine h2.mono (fun p _ => le_of_eq (congrArg abs ?_)) ?_
  · change s p = P.ι p.2 * s p + (1 - P.ι p.2) * s p
    ring
  · have h3 : 0 ≤ K*η*‖(θ:Space) - ν‖ := by positivity
    have h4 := abs_nonneg (freezeConst 2 P.par.Λ I₀ P.R)
    unfold incrementConst
    nlinarith [mul_nonneg h4 h3]

/-- The increment of `τ` on whole sections. -/
theorem PhysicalBounds.tau_increment (H : D.PhysicalBounds K)
    (hd : ‖(θ:Space) - ν‖ ≤ aperture P I₀) : D.SliceBound θ
      (fun p => PhaseSlab.tau D.phase p θ - PhaseSlab.tau D.phase p ν)
        (incrementConst P I₀ K * η * ‖(θ:Space) - ν‖) := by
  let s : ℝ × Space → ℝ := fun p => PhaseSlab.size D.slab p
    (two ((D.phase.jet p θ).chi - (D.phase.jet p ν).chi))
  let w : ℝ × Space → ℝ := fun p => PhaseSlab.tau D.phase p θ - PhaseSlab.tau D.phase p ν
  have hs : ContinuousOn s (Icc 0 S ×ˢ univ) := D.shear_size_continuous D.frame θ ν
  have hw : ContinuousOn w (Icc 0 S ×ˢ univ) := (tau_contDiff D.phase θ).continuousOn.sub
    (tau_contDiff D.phase ν).continuousOn
  have hι : Continuous fun p : ℝ × Space => P.ι p.2 := P.ι_spec.1.continuous.comp continuous_snd
  have hE : 0 ≤ K*η := mul_nonneg (zero_le_one.trans H.one_le) H.η_mem.1.le
  have hn : 0 ≤ ‖(θ:Space) - ν‖ := norm_nonneg _
  have h6 : √3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h1 : D.SliceBound θ (fun p => P.ι p.2 * w p)
      (|freezeConst 2 P.par.Λ I₀ P.R| * ‖(θ:Space) - ν‖ * (3*(K*η))) := fun t ht v => by
    have hM : ∀ α ∈ shortArc θ ν, ∀ r,
        eLpNorm (fun x => gradSize D.toBufferSlab D.tauArray α (t,x)) 2
            ((sectionArea D.phase t r α).restrict (closedBall 0 (radiusTwo 2 P.par.Λ P.R))) +
          eLpNorm (fun x => angleSize D.tauArray α (t,x)) 2
            ((sectionArea D.phase t r α).restrict (closedBall 0 (radiusTwo 2 P.par.Λ P.R))) ≤
        ENNReal.ofReal (3*(K*η)) := fun α _ r => by
      rw [show 3*(K*η) = K*η + 2*(K*η) by ring,ENNReal.ofReal_add hE (by positivity)]
      refine add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_)
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_)
      · rw [D.tauArray_grad]
        exact H.tau_grad α t ht r
      · refine (eLpNorm_mono fun x => ?_).trans
          (((H.turn_section α).smul zero_le_two) t ht r)
        refine (Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)).trans_le ?_
        refine (D.tauArray_angle D.frame (p := (t,x)) ht α).trans (le_trans ?_ (le_abs_self _))
        exact mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg _)
    have h2 := (BufferInput.freezing_section (Q := D.input) D.tauArray_slab hd ht hM v).2
    refine restrict_mono (g := fun x => ‖D.tauArray (t,x) θ - D.tauArray (t,x) ν‖)
      Metric.isClosed_closedBall.measurableSet (.of_forall fun x _ => ?_)
      (.of_forall fun x hx => ?_)
      ((eLpNorm_norm _).trans_le (h2.trans ?_))
    · refine (cutoff_abs P x _).trans (le_of_eq ?_)
      rw [abs_norm,EuclideanSpace.norm_eq,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)]
      rfl
    · change P.ι x * _ = 0
      rw [cutoff_far P hx,zero_mul]
    · rw [← ENNReal.ofReal_mul' (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hn) (by positivity))
  have h2 := ((H.exterior_section θ ν).smul zero_le_two).mono (f := fun p => (1 - P.ι p.2) * w p)
    (fun p hp => by
      have h3 := D.tau_increment_le D.frame hp θ ν
      have h4 : 0 ≤ 1 - P.ι p.2 := sub_nonneg.mpr (P.ι_spec.2.1 p.2).2
      have h5 : 0 ≤ s p := PhaseSlab.size_nonneg _ _
      rw [abs_mul,abs_of_nonneg h4]
      refine le_trans ?_ (le_abs_self _)
      calc (1 - P.ι p.2) * |w p| ≤ (1 - P.ι p.2) * (2 * s p) :=
            mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h6 h5)) h4
        _ = 2 * ((1 - P.ι p.2) * s p) := by ring) le_rfl
  have h3 := h1.add ((hι.continuousOn).mul hw) ((continuousOn_const.sub hι.continuousOn).mul hw)
    h2 (by positivity) (by positivity)
  refine h3.mono (fun p _ => le_of_eq (congrArg abs ?_)) ?_
  · change w p = P.ι p.2 * w p + (1 - P.ι p.2) * w p
    ring
  · have h3 : 0 ≤ K*η*‖(θ:Space) - ν‖ := by positivity
    have h4 := abs_nonneg (freezeConst 2 P.par.Λ I₀ P.R)
    unfold incrementConst
    nlinarith [mul_nonneg h4 h3]

/-- The linearized chord on the part of a section in `B_{3R}`. -/
theorem PhysicalBounds.chord_increment (H : D.PhysicalBounds K)
    (hd : ‖(θ:Space) - ν‖ ≤ aperture P I₀) {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ) :
    eLpNorm (fun x => D.slab.length (t,x) (D.N (t,x) θ - D.N (t,x) ν -
        normalJ D.phase (t,x) ν ((θ:Space) - ν))) 2
      ((sectionArea D.phase t v θ).restrict (closedBall 0 (3*P.R))) ≤
        ENNReal.ofReal (incrementConst P I₀ K * η * ‖(θ:Space) - ν‖^2) := by
  have hE : 0 ≤ K*η := mul_nonneg (zero_le_one.trans H.one_le) H.η_mem.1.le
  have hn : 0 ≤ ‖(θ:Space) - ν‖ := norm_nonneg _
  have hM : ∀ α ∈ shortArc θ ν, ∀ r,
      eLpNorm (fun x => gradSize D.toBufferSlab (D.slotArray D.frame) α (t,x)) 2
          ((sectionArea D.phase t r α).restrict (closedBall 0 (radiusTwo 2 P.par.Λ P.R))) +
        eLpNorm (fun x => angleSize (D.slotArray D.frame) α (t,x)) 2
          ((sectionArea D.phase t r α).restrict (closedBall 0 (radiusTwo 2 P.par.Λ P.R))) ≤
      ENNReal.ofReal (2*(K*η)) := fun α _ r => by
    rw [two_mul,ENNReal.ofReal_add hE hE]
    refine add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_) ?_
    · rw [D.slotArray_grad D.frame]
      exact H.slot_grad α t ht r
    · rw [← eLpNorm_indicator_eq_eLpNorm_restrict Metric.isClosed_closedBall.measurableSet]
      refine (eLpNorm_mono fun x => ?_).trans (H.slot_turn α t ht r)
      by_cases hx : x ∈ closedBall (0:Space) (radiusTwo 2 P.par.Λ P.R)
      · rw [indicator_of_mem hx,indicator_of_mem (s := Icc 0 S ×ˢ
          closedBall (0:Space) (radiusTwo 2 P.par.Λ P.R)) (a := (t,x)) ⟨ht,hx⟩]
        refine (Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)).trans_le ?_
        exact (D.slotArray_angle D.frame (p := (t,x)) ht α).trans (le_abs_self _)
      · rw [indicator_of_notMem hx,norm_zero]
        exact norm_nonneg _
  refine (BufferInput.linear_chord D.input hd ht hM v).trans ?_
  rw [← ENNReal.ofReal_mul' (by positivity),← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 0 ≤ K*η*‖(θ:Space) - ν‖^2 := by positivity
  have h4 := abs_nonneg (freezeConst 2 P.par.Λ I₀ P.R)
  have h5 := le_abs_self (freezeConst 2 P.par.Λ I₀ P.R)
  have h6 : 2*π ≤ 7 := by linarith [Real.pi_lt_d2]
  unfold incrementConst
  calc π/2 * ‖(θ:Space) - ν‖ * (2 * freezeConst 2 P.par.Λ I₀ P.R * ‖(θ:Space) - ν‖ * (2*(K*η)))
      = 2*π * (freezeConst 2 P.par.Λ I₀ P.R * (K*η*‖(θ:Space) - ν‖^2)) := by ring
    _ ≤ 2*π * (|freezeConst 2 P.par.Λ I₀ P.R| * (K*η*‖(θ:Space) - ν‖^2)) := by gcongr
    _ ≤ 7 * (|freezeConst 2 P.par.Λ I₀ P.R| * (K*η*‖(θ:Space) - ν‖^2)) := by gcongr
    _ ≤ _ := by nlinarith

/-- The increment of `b⁻¹` is small in all angles. -/
theorem PhysicalBounds.lapse_increment (H : D.PhysicalBounds K) (θ ν : Sphere) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S) : |(D.b p θ)⁻¹ - (D.b p ν)⁻¹| ≤
      incrementConst P I₀ K * η * ‖(θ:Space) - ν‖ := by
  have hh := D.h_mem.1
  have hn : 0 ≤ ‖(θ:Space) - ν‖ := norm_nonneg _
  have h1 : ‖D.b p θ - D.b p ν‖ ≤ 128*h * (π/2 * ‖(θ:Space) - ν‖) := by
    refine sphere_increment (fun α => PhaseSlab.lapse_smooth D.phase hp (mem_univ α))
      (by positivity) (fun α => ?_) θ ν
    have h2 := D.normalized.close p.1 hp p.2 α
    have h3 := abs_nonneg (D.b (p.1,p.2) α - 1)
    have h4 : 0 ≤ D.gramDefect (p.1,p.2) α := D.gramDefect_nonneg _ _
    change ‖D.db (p.1,p.2) α‖ ≤ _
    linarith
  have hb (α : Sphere) : (2:ℝ)⁻¹ ≤ D.b p α := (D.charts.b_mem p.1 hp p.2 α).1
  have hb0 (α : Sphere) : 0 < D.b p α := by linarith [hb α]
  have h5 : (2:ℝ)⁻¹ * 2⁻¹ ≤ D.b p θ * D.b p ν :=
    mul_le_mul (hb θ) (hb ν) (by norm_num) (hb0 θ).le
  rw [inv_sub_inv (hb0 θ).ne' (hb0 ν).ne',abs_div,abs_of_pos (mul_pos (hb0 θ) (hb0 ν)),
    abs_sub_comm,div_le_iff₀ (mul_pos (hb0 θ) (hb0 ν))]
  have h6 : h ≤ K*η := H.chart_le
  have h7 : 0 ≤ K*η := hh.trans h6
  have h8 : π ≤ 4 := Real.pi_le_four
  have h9 : 0 ≤ |freezeConst 2 P.par.Λ I₀ P.R| * (K*η*‖(θ:Space) - ν‖) := by positivity
  have h10 : 1024 * (K*η*‖(θ:Space) - ν‖) ≤ incrementConst P I₀ K * η * ‖(θ:Space) - ν‖ := by
    unfold incrementConst
    nlinarith
  have h11 : 0 ≤ 1024 * (K*η*‖(θ:Space) - ν‖) := by positivity
  calc |D.b p θ - D.b p ν| ≤ 128*h * (π/2 * ‖(θ:Space) - ν‖) := h1
    _ ≤ 128*(K*η) * (4/2 * ‖(θ:Space) - ν‖) := by gcongr
    _ = 1024 * (K*η*‖(θ:Space) - ν‖) * ((2:ℝ)⁻¹ * 2⁻¹) := by ring
    _ ≤ _ := mul_le_mul h10 h5 (by norm_num) (h11.trans h10)

theorem PhysicalBounds.increments (H : D.PhysicalBounds K) :
    D.IncrementBounds (incrementConst P I₀ K) where
  one_le := one_le_incrementConst P I₀ H.one_le
  tau _ _ hd := H.tau_increment hd
  shear _ _ hd := H.shear_increment hd
  chord _ _ hd _ ht v := H.chord_increment hd ht v
  lapse θ ν _ hp := H.lapse_increment θ ν hp

end PreparedBuffer
end Curvature.Optical.Buffer
