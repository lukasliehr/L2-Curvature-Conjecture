import Curvature.Optical.Buffer.Angular.OwnBounds
import Curvature.Optical.Buffer.HalfComparison
import Curvature.Optical.Buffer.Heat.TorsionEnergy
import Curvature.Optical.Buffer.SymbolEstimates

/-!
# Cutoff torsion on the target face, `st:a19-angular-heat:one-forms`

The components `f_i = ιζ(E_i)` in the common spatial frame are smooth scalar families on the slab.
Their differentials along the sections and in the angle are bounded by `Cη` on every face. The half
order comparison on the arc from ω to ν applies to each component. The increments vanish outside
the support of ι, and the frame is orthonormal at each point, which gives the increment of `ιζ` with
its extension by zero on the normals. The last part is the form which enters the heat estimates of
an angular cap.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt roundAngle)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open MassiveShear (zeta_screen)
open Metric (closedBall)
open PhaseSlab (face)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : Preparation p₀} {S h η I₀ δ : ℝ} {ν θ : Sphere}

/-- The half order comparison for a scalar family with bounds at every angle and level. -/
theorem PreparedBuffer.scalar_comparison (D : PreparedBuffer P S h η I₀) (T : TargetCap P I₀ δ ν θ)
    {f : ℝ × Space → Sphere → ℝ} (hf : SlabScalar S f) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ w α, D.regionNorm univ w α (tanSize D.toBufferSlab f α) +
      D.regionNorm univ w α (fun p => angularD (f p) α) ≤ ENNReal.ofReal K) (v : ℝ) :
    D.regionNorm (Icc 0 S ×ˢ closedBall (0:Space) (3*P.R)) v θ (fun p => f p ν - f p θ) ≤
      ENNReal.ofReal (halfConst P.par.Λ I₀ P.R * K * √δ) := by
  obtain ⟨-,h1,-,-,-,h2,-⟩ := D.cap_arc T
  rcases eq_or_ne θ ν with h3 | h3
  · subst h3
    simp only [sub_self,BufferSlab.regionNorm]
    exact (eLpNorm_zero (ε := ℝ)).trans_le zero_le
  have H := h1 h3
  refine (D.input.half_comparison H (T.mem.trans T.le) hf hK (fun s _ w => hD w (H.arc s)) v).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h12 : √(roundAngle θ ν) ≤ 2 * √δ := by
    rw [show 2 * √δ = √(2^2*δ) by
      rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [h2.1,Real.pi_lt_d2,T.pos])
  have h13 := mul_nonneg (BufferInput.stepConst_nonneg (Λ := P.par.Λ) (I₀ := I₀) (R := P.R)) hK
  rw [halfConst]
  nlinarith [mul_le_mul_of_nonneg_left h12 h13]

/-- The length on the tangent plane of a section, for the differential of a smooth function, is at
most the length of the projected differential. -/
theorem BufferSlab.tanLength_le_slope {Λ : ℝ} (B : BufferSlab S Λ) (α : Sphere)
    {g : ℝ × Space → ℝ} (hg : ContDiffOn ℝ ∞ g (Icc 0 S ×ˢ (univ : Set Space))) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S) : B.tanLength p α (fderiv ℝ (fun x => g (p.1,x)) p.2) ≤
      B.phase.size p α (one (B.phase.gradP α g p)) := by
  set φ := fderiv ℝ (fun x => g (p.1,x)) p.2 with hφ
  obtain ⟨-,⟨v,hv,hl,he⟩,-⟩ := B.tanLength_spec hp α φ
  set r := B.tanLength p α φ with hr
  have hr₀ : 0 ≤ r := B.tanLength_nonneg φ
  have hj : B.phase.proj p α ((0:ℝ),v) = ((0:ℝ),v) := by
    have h := proj_spatial B.phase α (fun _ => v) p
    rwa [show B.slab.slice p v (PhaseSlab.normal B.phase p α) = 0 from hv,zero_smul,sub_zero] at h
  have hs : AngularGeometry.pull (B.phase.proj p α) (one (B.phase.gradP α g p)) =
      one (B.phase.gradP α g p) := ContinuousMultilinearMap.ext fun m =>
    congrArg (diff (Time.Domain.closedInterval B.pos) g p)
      ((B.phase.laws (p := p) hp (mem_univ α)).proj_proj (m 0))
  have h₁ : φ v = one (B.phase.gradP α g p) fun _ : Fin 1 => ((0:ℝ),v) := by
    change φ v = diff (Time.Domain.closedInterval B.pos) g p (B.phase.proj p α ((0:ℝ),v))
    rw [hj]
    refine Eq.trans ?_ (PhaseSlab.diff_slice (function_of_contDiff hg) hp B.slab v).symm
    rw [mvfderiv,mfderiv_eq_fderiv]
    rfl
  have h₂ := tensor_le (D := B.slab) hp hs fun _ : Fin 1 => ((0:ℝ),v)
  rw [← h₁,Fin.prod_univ_one,he] at h₂
  have h₃ : r ^ 2 ≤ B.phase.size p α (one (B.phase.gradP α g p)) * r :=
    (le_abs_self _).trans (h₂.trans (mul_le_mul_of_nonneg_left hl (B.phase.size_nonneg _)))
  rcases hr₀.eq_or_lt with h₄ | h₄
  · rw [← h₄]
    exact B.phase.size_nonneg _
  · exact le_of_mul_le_mul_right (by rwa [sq] at h₃) h₄

namespace PreparedBuffer

variable (D : PreparedBuffer P S h η I₀) (i : Fin 3)

theorem cutTorsion_contDiff (θ : Sphere) :
    ContDiffOn ℝ ∞ (D.cutTorsion i θ) (Icc 0 S ×ˢ (univ : Set Space)) :=
  ((P.ι_spec.1.comp contDiff_snd).contDiffOn).mul (function_contDiff (spatial_value_smooth
    (MassiveShear.screen_tensor (zeta_screen D.phase) (mem_univ θ)).smooth
      (Y := fun _ : Fin 1 => D.frame.E i) fun _ => D.frame.smooth i))

/-- The components of the cut torsion are smooth through both caps in all variables. -/
theorem cutTorsion_smooth {t : ℝ} (ht : t ∈ Icc 0 S) :
    ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞
      fun z : Space × Sphere => D.cutTorsion i z.2 (t,z.1) := by
  have h₁ : D.phase.JointFunction fun p θ => (D.phase.jet p θ).zeta ((0:ℝ),D.frame.E i p) :=
    PhaseSlab.joint_evaluation (zeta_screen D.phase).smooth
      (Y := fun (_ : Fin 1) p => ((0:ℝ),D.frame.E i p)) fun _ => D.frame.smooth i
  exact ((P.ι_spec.1.contMDiff).comp contMDiff_fst).mul (PhaseSlab.joint_time h₁ ht)

theorem cutTorsion_scalar : SlabScalar S fun q θ => D.cutTorsion i θ q where
  borel θ := (continuousOn_iff_continuous_restrict.mp
    (D.cutTorsion_contDiff i θ).continuousOn).measurable
  smooth t ht := (D.cutTorsion_smooth i ht).of_le (by simp)

/-- The components vanish outside the ball of radius `3R_*`. -/
theorem cutTorsion_far (θ : Sphere) {q : ℝ × Space} (hq : q.2 ∉ closedBall (0:Space) (3*P.R)) :
    D.cutTorsion i θ q = 0 := by
  have h : 2*P.R ≤ ‖q.2‖ := by
    rw [mem_closedBall_zero_iff,not_le] at hq
    linarith [P.R_pos]
  rw [cutTorsion,P.ι_spec.2.2.2.2 _ h,zero_mul]

/-- The increment of the torsion with its extensions by zero is bounded by the increments of the
three components. -/
theorem torsion_components (θ ν : Sphere) {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) :
    PhaseSlab.size D.slab q (one (P.ι q.2 • ((D.phase.jet q θ).zeta - (D.phase.jet q ν).zeta))) ≤
      ∑ i, |D.cutTorsion i ν q - D.cutTorsion i θ q| := by
  refine (D.toBufferSlab.size_one_sum D.frame hq ?_).trans_eq
    (Finset.sum_congr rfl fun i _ => ?_)
  · rw [smul_apply,sub_apply]
    have h₁ : (D.phase.jet q θ).zeta (D.slab.T q) = 0 := D.toBufferSlab.zeta_time hq θ
    have h₂ : (D.phase.jet q ν).zeta (D.slab.T q) = 0 := D.toBufferSlab.zeta_time hq ν
    exact (congrArg (P.ι q.2 • ·) (by rw [h₁,h₂,sub_zero])).trans (smul_zero _)
  · rw [smul_apply,sub_apply,smul_eq_mul,cutTorsion,cutTorsion,abs_sub_comm,mul_sub]

/-- The own face bound for the increment from the bounds of the components. -/
theorem torsion_increment (T : TargetCap P I₀ δ ν θ) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ (v : ℝ) (α : Sphere) (i : Fin 3),
      eLpNorm (fun q => D.phase.size q α (one (D.phase.gradP α (D.cutTorsion i α) q))) 2
          (face D.phase v α) +
        eLpNorm (fun q => angularD (fun β => D.cutTorsion i β q) α) 2 (face D.phase v α) ≤
          ENNReal.ofReal K) (v : ℝ) :
    eLpNorm (fun q => PhaseSlab.size D.slab q
        (one (P.ι q.2 • ((D.phase.jet q θ).zeta - (D.phase.jet q ν).zeta)))) 2
          (face D.phase v θ) ≤ ENNReal.ofReal (3 * halfConst P.par.Λ I₀ P.R * K * √δ) := by
  let g (i : Fin 3) (q : ℝ × Space) : ℝ := D.cutTorsion i ν q - D.cutTorsion i θ q
  have hs := D.toBufferSlab.face_slab v θ
  have h₁ (i : Fin 3) : eLpNorm (g i) 2 (face D.phase v θ) ≤
      ENNReal.ofReal (halfConst P.par.Λ I₀ P.R * K * √δ) := by
    have h₂ := D.scalar_comparison T (D.cutTorsion_scalar i) hK (fun w α => ?_) v
    · refine le_trans (le_of_eq ?_) h₂
      have hU : MeasurableSet (Icc 0 S ×ˢ closedBall (0:Space) (3*P.R)) :=
        measurableSet_Icc.prod measurableSet_closedBall
      rw [BufferSlab.regionNorm,← eLpNorm_indicator_eq_eLpNorm_restrict hU]
      refine eLpNorm_congr_ae (hs.mono fun q hq => ?_)
      by_cases h : q.2 ∈ closedBall (0:Space) (3*P.R)
      · exact (indicator_of_mem (s := Icc 0 S ×ˢ closedBall (0:Space) (3*P.R)) ⟨hq.1,h⟩ (g i)).symm
      · rw [indicator_of_notMem fun h' => h h'.2]
        change D.cutTorsion i ν q - D.cutTorsion i θ q = 0
        rw [D.cutTorsion_far i ν h,D.cutTorsion_far i θ h,sub_zero]
    · refine (add_le_add ?_ (le_of_eq ?_)).trans (hD w α i)
      · rw [BufferSlab.regionNorm,Measure.restrict_univ]
        refine eLpNorm_mono_ae_real ((D.toBufferSlab.face_slab w α).mono fun q hq => ?_)
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tanSize D.toBufferSlab
          (fun q θ => D.cutTorsion i θ q) α q from D.toBufferSlab.tanLength_nonneg _)]
        exact D.toBufferSlab.tanLength_le_slope α (D.cutTorsion_contDiff i α) hq.1
      · rw [BufferSlab.regionNorm,Measure.restrict_univ]
  have h₃ (i : Fin 3) : AEStronglyMeasurable (fun q => |g i q|) (face D.phase v θ) :=
    BufferSlab.face_measurable (B := D.toBufferSlab) (((D.cutTorsion_contDiff i ν).continuousOn.sub
      (D.cutTorsion_contDiff i θ).continuousOn).abs) v
  have h₄ : eLpNorm (fun q => PhaseSlab.size D.slab q
      (one (P.ι q.2 • ((D.phase.jet q θ).zeta - (D.phase.jet q ν).zeta)))) 2 (face D.phase v θ) ≤
        eLpNorm (fun q => ∑ i, |g i q|) 2 (face D.phase v θ) := by
    refine eLpNorm_mono_ae_real (hs.mono fun q hq => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (PhaseSlab.size_nonneg _ _)]
    exact D.torsion_components θ ν hq.1
  have h₅ : eLpNorm (fun q => ∑ i, |g i q|) 2 (face D.phase v θ) ≤
      ∑ i, eLpNorm (fun q => |g i q|) 2 (face D.phase v θ) := by
    refine le_trans (le_of_eq (congrArg (fun F => eLpNorm F 2 (face D.phase v θ)) ?_))
      (eLpNorm_sum_le (fun i _ => h₃ i) one_le_two)
    exact funext fun q => (Finset.sum_apply q Finset.univ fun i q => |g i q|).symm
  refine h₄.trans (h₅.trans ((Finset.sum_le_sum fun i _ =>
    (eLpNorm_norm (g i)).trans_le (h₁ i)).trans_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end PreparedBuffer

/-- **Theorem** `st:a19-angular-heat:one-forms`. The constant depends on the choices of the angular
prefix alone. The first estimate holds on every face `H_{v,ω}` for the differentials along the
sections and in the angle of `f_i = ιζ_ω(E_i)`. The second one is the comparison of the torsions of
two angles at the same point, each extended by zero on T and on its own normal, on the own faces of
ω, for `|ω-ν| ≤ δ` and `0 < δ ≤ c_F`. The third statement is the second one for an angular cap over
the same buffer. -/
theorem AngularPrefix.cutoff_torsion (P : AngularChoices p₀) : ∃ C : ℝ, 0 < C ∧
    ∀ {S h η : ℝ} (D : AngularPrefix P S h η),
      (∀ (v : ℝ) (θ : Sphere) (i : Fin 3),
        eLpNorm (fun q => D.buffer.phase.size q θ
            (one (D.buffer.phase.gradP θ (D.buffer.cutTorsion i θ) q))) 2
              (face D.buffer.phase v θ) +
          eLpNorm (fun q => angularD (fun ν => D.buffer.cutTorsion i ν q) θ) 2
            (face D.buffer.phase v θ) ≤ ENNReal.ofReal (C*η)) ∧
      (∀ δ ∈ Ioc 0 (aperture P.toPreparation P.I₀), ∀ θ ν : Sphere, ‖θ.val - ν.val‖ ≤ δ →
        D.buffer.toOpticalSlab.ownNorm 2 θ (fun q => ‖PhaseSlab.size D.buffer.slab q
          (one (P.ι q.2 • ((D.buffer.phase.jet q θ).zeta -
            (D.buffer.phase.jet q ν).zeta)))‖ₑ) ≤ ENNReal.ofReal (C*η*√δ)) ∧
      ∀ {F : CapChoices} {cs : ℝ} {j : ℕ} (K : AngularCap P.toPreparation F S h η P.I₀ cs j),
        K.toPreparedBuffer = D.buffer → K.HeatEstimates C := by
  obtain ⟨C,hC,hb⟩ := AngularPrefix.cut_torsion_derivatives P
  set H := halfConst P.par.Λ P.I₀ P.R with hH
  have hH₀ : 0 ≤ H := mul_nonneg (by norm_num) BufferInput.stepConst_nonneg
  have key {S h η : ℝ} (D : AngularPrefix P S h η) {δ : ℝ}
      (hδ : δ ∈ Ioc 0 (aperture P.toPreparation P.I₀)) (θ ν : Sphere)
      (hd : ‖θ.val - ν.val‖ ≤ δ) (v : ℝ) :
      eLpNorm (fun q => PhaseSlab.size D.buffer.slab q (one (P.ι q.2 •
        ((D.buffer.phase.jet q θ).zeta - (D.buffer.phase.jet q ν).zeta)))) 2
          (face D.buffer.phase v θ) ≤ ENNReal.ofReal ((C + 3*H*C)*η*√δ) := by
    have hη := D.size.1.le
    refine (D.buffer.torsion_increment ⟨hδ.1,hδ.2,hd⟩ (mul_nonneg hC.le hη) (hb D) v).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h₁ : 0 ≤ C*η*√δ := by positivity
    rw [← hH]
    linarith
  refine ⟨C + 3*H*C,by positivity,fun {S h η} D => ⟨fun v θ i => ?_,fun δ hδ θ ν hd => ?_,
    fun {F cs j} K hK ν θ hθ v => ?_⟩⟩
  · refine (hb D v θ i).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ D.size.1.le))
    exact le_add_of_nonneg_right (by positivity)
  · exact iSup_le fun v => (eLpNorm_enorm _).trans_le (key D hδ θ ν hd v)
  · have h₁ := K.spectral_spec ν
    have h₂ := key D ⟨h₁.2.2.1,h₁.2.2.2.1.trans h₁.2.2.2.2.1⟩ θ ν (K.mem_cap.mp hθ) v
    rw [← hK,Real.sqrt_eq_rpow] at h₂
    exact h₂

end Curvature.Optical.Buffer
