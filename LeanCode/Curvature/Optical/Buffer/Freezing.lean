import Curvature.Optical.Buffer.SlabArray

/-!
# Angular comparison at a fixed comparison level

For `st:a19-optical-buffer:freezing`. For each angle ϑ on the short arc the point q of the level v
of `u_ω` is projected to the level v of `u_ϑ` with the same planar labels. Integration along the arc
compares `F_ω(q)` with `F_ϑ(π_ϑq)`, and integration along the label coordinate compares `F_ϑ(π_ϑq)`
with `F_ϑ(q)`. Both integrals are taken in `L²` with Minkowski's inequality. The proof uses only the
time measure λ, so it covers the faces and the single sections.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt roundAngle)
open Dispersive (angularD)
open Metric (closedBall)
open NormalizedPhase (AngularBasis)
open PhaseSlab (roundH sectionArea face)

/-- The shorter arc `cos τ α + sin τ e`, `0 ≤ τ ≤ ℓ`, from α to ν. -/
def shortArc (α ν : Sphere) : Set Sphere :=
  {θ | ∃ τ ∈ Icc 0 (roundAngle α ν), θ.val = Real.cos τ • α.val + Real.sin τ • arcDir α ν}

theorem ShortPair.mem_shortArc {α ν θ : Sphere} (h : ShortPair α ν) :
    θ ∈ shortArc α ν ↔ ∃ τ ∈ Icc 0 (roundAngle α ν), h.arc τ = θ :=
  exists_congr fun τ => and_congr_right fun _ =>
    ⟨fun h1 => Subtype.ext ((h.arc_apply τ).trans h1.symm),fun h1 => h1 ▸ h.arc_apply τ⟩

variable {S Λ A I₀ C η R : ℝ} {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The norm `‖g‖_{v,ϑ;E}` for `E = [0,S] × B_ρ`, the `L²` norm with the measure
`dλ(t) dA_{t,v,ϑ}`. -/
def BufferSlab.levelNorm (B : BufferSlab S Λ) (m : Measure ℝ) (ρ v : ℝ) (θ : Sphere)
    (g : ℝ × Space → E) : ℝ≥0∞ :=
  eLpNorm g 2 ((B.timeFace m v θ).restrict (Icc 0 S ×ˢ closedBall 0 ρ))

/-- The constant `C_F = 3A³ + 13A⁴B`. -/
def freezeConst (A Λ I₀ R : ℝ) : ℝ := 3*A^3 + 13*A^4*BufferSlab.phaseConst A Λ I₀ (3*R)

namespace BufferInput

variable (Q : BufferInput S Λ A I₀ C η R)
include Q

omit Q in
theorem slab_strong {B : BufferSlab S Λ} {m : Measure ℝ} [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {G : ℝ × Space → E} (hG : Measurable fun p => G (slabMap S p))
    (ρ v : ℝ) (θ : Sphere) :
    AEStronglyMeasurable G ((B.timeFace m v θ).restrict (Icc 0 S ×ˢ closedBall 0 ρ)) := by
  refine ⟨_,hG.stronglyMeasurable,?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_closedBall)] with q hq
  rw [slabMap_eq hq.1]

/-- The conditions which `c_F` imposes on the angle. -/
theorem angle_conditions {d : ℝ} (h : d ≤ BufferSlab.angleConst A Λ I₀ (3*R)) :
    d ≤ (64*A^9)⁻¹ ∧ d ≤ 1/64 ∧
      Real.pi/2 * (BufferSlab.phaseConst A Λ I₀ (3*R) * d) ≤ 1/4 := by
  have hA := Q.charts.one_le
  have h1 : d ≤ (64*A^9)⁻¹ := h.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : d ≤ (2*Real.pi*(A*√Λ)*BufferSlab.phaseConst A Λ I₀ (3*R))⁻¹ :=
    h.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb := zero_lt_one.trans_le Q.constants_pos.1
  have ha := Q.charts.scale_one_le
  have hp := Real.pi_pos
  refine ⟨h1,h1.trans ?_,?_⟩
  · rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith [one_le_pow₀ hA (n := 9)])
  · obtain ⟨b,hb'⟩ : ∃ b, b = BufferSlab.phaseConst A Λ I₀ (3*R) := ⟨_,rfl⟩
    rw [← hb'] at hb h2 ⊢
    have h3 : 2*Real.pi*b ≤ 2*Real.pi*(A*√Λ)*b := by nlinarith [mul_pos hp hb]
    have h4 : d ≤ (2*Real.pi*b)⁻¹ := h2.trans (inv_anti₀ (by positivity) h3)
    calc Real.pi/2*(b*d) = (Real.pi/2*b)*d := by ring
      _ ≤ (Real.pi/2*b)*(2*Real.pi*b)⁻¹ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 1/4 := by field_simp; norm_num

theorem shortPair {α ν : Sphere} (h0 : α ≠ ν)
    (h : ‖α.val - ν.val‖ ≤ BufferSlab.angleConst A Λ I₀ (3*R)) : ShortPair α ν :=
  ⟨norm_pos_iff.mpr (sub_ne_zero.mpr fun h1 => h0 (Subtype.ext h1)),(Q.angle_conditions h).2.1⟩

variable {m : Measure ℝ} [IsFiniteMeasure m] (hm : ∀ᵐ t ∂m, t ∈ Icc 0 S)
include hm

/-- A function controlled at the projected points has a controlled norm on the target. -/
theorem projected_norm {θ α : Sphere} (a : AngularBasis θ) (hd : ‖θ.val - α.val‖ ≤ (64*A^9)⁻¹)
    (v s : ℝ) {G : ℝ × Space → ℝ} (hG : Measurable fun p => G (slabMap S p)) {D : ℝ × Space → E}
    (h : ∀ p, p.1 ∈ Icc 0 S → ‖p.2‖ ≤ 3*R → Q.u (p.1,p.2,α) = v →
      ‖Q.levelPoint a s p‖ ≤ radiusTwo A Λ R ∧ ‖D p‖ ≤ G (p.1,Q.levelPoint a s p)) :
    Q.levelNorm m (3*R) v α D ≤
      ENNReal.ofReal (√2*A^2) * Q.levelNorm m (radiusTwo A Λ R) s θ G := by
  have hK (ρ : ℝ) : MeasurableSet (Icc 0 S ×ˢ closedBall (0:Space) ρ) :=
    measurableSet_Icc.prod measurableSet_closedBall
  obtain ⟨g,hg⟩ : ∃ g : ℝ × Space → ℝ≥0∞, g = (Icc 0 S ×ˢ closedBall 0 (radiusTwo A Λ R)).indicator
    fun q => ‖G (slabMap S q)‖ₑ := ⟨_,rfl⟩
  have hgm : Measurable g := hg ▸ hG.enorm.indicator (hK _)
  have h1 : ∀ᵐ p ∂(Q.timeFace m v α).restrict (Icc 0 S ×ˢ closedBall 0 (3*R)),
      ‖D p‖ₑ ≤ ‖g ((slabMap S p).1,Q.levelPoint a s (slabMap S p))‖ₑ := by
    filter_upwards [ae_restrict_mem (hK (3*R)),ae_restrict_of_ae (BufferSlab.timeFace_ae hm)]
      with p hp hp'
    obtain ⟨h2,h3⟩ := h p hp.1 (mem_closedBall_zero_iff.mp hp.2) hp'.2
    have h4 : (p.1,Q.levelPoint a s p) ∈ Icc 0 S ×ˢ closedBall (0:Space) (radiusTwo A Λ R) :=
      ⟨hp.1,mem_closedBall_zero_iff.mpr h2⟩
    rw [slabMap_eq hp.1,hg,indicator_of_mem h4,slabMap_eq (p := (p.1,Q.levelPoint a s p)) hp.1,
      enorm_enorm]
    exact enorm_le_iff_norm_le.mpr (h3.trans (le_abs_self _))
  have h2 : eLpNorm g 2 (Q.timeFace m s θ) = Q.levelNorm m (radiusTwo A Λ R) s θ G := by
    rw [hg,eLpNorm_indicator_eq_eLpNorm_restrict (hK _),eLpNorm_enorm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (hK (radiusTwo A Λ R))] with q hq
    rw [slabMap_eq hq.1]
  rw [← h2]
  exact (eLpNorm_mono_enorm_ae h1).trans ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (BufferSlab.levelPoint_norm hm Q.charts a hd v s hgm))

variable {F : ℝ × Space → Sphere → EuclideanSpace ℝ ι} (hF : SlabArray S F) {α ν : Sphere}
    (h : ShortPair α ν) (hd : ‖α.val - ν.val‖ ≤ BufferSlab.angleConst A Λ I₀ (3*R)) {τ : ℝ}
    (hτ : τ ∈ Icc 0 (roundAngle α ν))

omit hm [IsFiniteMeasure m] in
include h hd hτ in
/-- The geometry at a target point in K. The phase of the angle `γ(τ)` differs from the level by at
most `D/2`, and the points at labels in the comparison interval lie in `B_{r₁}`. -/
theorem arc_geometry {v : ℝ} {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (hx : ‖p.2‖ ≤ 3*R)
    (hv : Q.u (p.1,p.2,α) = v) :
    |Q.u (p.1,p.2,h.arc τ) - v| ≤
        Real.pi/2 * (BufferSlab.phaseConst A Λ I₀ (3*R) * ‖α.val - ν.val‖) ∧
      ∀ s, |s - v| ≤ Real.pi/2 * (BufferSlab.phaseConst A Λ I₀ (3*R) * ‖α.val - ν.val‖) →
        ∀ a : AngularBasis (h.arc τ), ‖Q.levelPoint a s p‖ ≤ radiusTwo A Λ R := by
  obtain ⟨-,h1,h2,-⟩ := Q.radii_order
  have hb := Q.constants_pos.1
  have h3 := (h.short_subarc (left_mem_Icc.mpr h.angle.1.le) (right_mem_Icc.mpr h.angle.1.le)).2.1
  rw [h.arc_zero,h.arc_end,zero_sub,abs_neg,abs_of_pos h.angle.1] at h3
  have h4 := Q.arc_phase hp h (x := p.2) (mem_closedBall_zero_iff.mpr (by linarith)) hτ.1
  rw [hv] at h4
  have h5 : BufferSlab.phaseConst A Λ I₀ (3*R) * τ ≤
      Real.pi/2 * (BufferSlab.phaseConst A Λ I₀ (3*R) * ‖α.val - ν.val‖) := by
    refine (mul_le_mul_of_nonneg_left (hτ.2.trans h3) (zero_le_one.trans hb)).trans_eq ?_
    ring
  refine ⟨h4.trans h5,fun s hs a => ?_⟩
  have h6 := (Q.angle_conditions hd).2.2
  have h7 : |s - Q.u (p.1,p.2,h.arc τ)| < 1 := by
    have h8 := abs_sub_le s v (Q.u (p.1,p.2,h.arc τ))
    rw [abs_sub_comm v] at h8
    linarith [h4.trans h5]
  have h8 := Q.levelPoint_mem hp a (x := p.2) (mem_closedBall_zero_iff.mpr hx) h7
  exact (mem_closedBall_zero_iff.mp h8).trans (by linarith)

omit hm [IsFiniteMeasure m] in
include h hd hτ in
theorem arc_close : ‖(h.arc τ).val - α.val‖ ≤ (64*A^9)⁻¹ := by
  have h1 := (h.short_subarc hτ (left_mem_Icc.mpr h.angle.1.le)).2.2
  rw [h.arc_zero] at h1
  exact h1.trans (Q.angle_conditions hd).1

omit hm [IsFiniteMeasure m] in
include hF in
theorem projected_borel {θ : Sphere} (a : AngularBasis θ) (s : ℝ) :
    Measurable fun p => F ((slabMap S p).1,Q.levelPoint a s (slabMap S p)) θ := by
  have h1 : Continuous fun p => Q.levelPoint a s (slabMap S p) :=
    slabMap_comp Q.pos.le ((Q.charts.levelPoint_continuousOn a).comp
      (f := fun p : ℝ × Space => (s,p)) (by fun_prop) fun p hp => ⟨mem_univ _,hp⟩)
  have h2 := (hF.global_borel Q.pos.le θ).comp
    ((slabMap_continuous (S := S)).fst.measurable.prodMk h1.measurable)
  refine Eq.subst (motive := Measurable) (funext fun p => ?_) h2
  rw [Function.comp_apply,slabMap_eq (p := ((slabMap S p).1,Q.levelPoint a s (slabMap S p)))
    (slabMap_mem Q.pos.le p).1]

include hF h hd hτ

/-- Step 2, the integration along the arc. -/
theorem arc_step {M : ℝ≥0∞} (v : ℝ) (hM : ∀ σ ∈ Icc 0 (roundAngle α ν),
      Q.levelNorm m (radiusTwo A Λ R) v (h.arc σ) (gradSize Q.toBufferSlab F (h.arc σ)) +
        Q.levelNorm m (radiusTwo A Λ R) v (h.arc σ) (angleSize F (h.arc σ)) ≤ M) :
    Q.levelNorm m (3*R) v α (fun p => F ((slabMap S p).1,
        Q.levelPoint (h.basis τ) v (slabMap S p)) (h.arc τ) -
          F ((slabMap S p).1,Q.levelPoint (h.basis 0) v (slabMap S p)) (h.arc 0)) ≤
      ENNReal.ofReal (τ - 0) * (ENNReal.ofReal (√2*A^2) *
        (ENNReal.ofReal (1 + 2*A*BufferSlab.phaseConst A Λ I₀ (3*R)) * M)) := by
  have hA := zero_lt_one.trans_le Q.charts.one_le
  obtain ⟨b,hb⟩ : ∃ b, b = BufferSlab.phaseConst A Λ I₀ (3*R) := ⟨_,rfl⟩
  have hb0 : 0 < b := hb ▸ zero_lt_one.trans_le Q.constants_pos.1
  have := BufferSlab.timeFace_sigmaFinite hm Q.charts v α
  rw [← hb]
  refine curve_norm (Φ := fun σ p => F ((slabMap S p).1,
      Q.levelPoint (h.basis σ) v (slabMap S p)) (h.arc σ)) (fun p => ?_)
    (fun σ => Q.projected_borel hF (h.basis σ) v) (fun σ hσ => ?_)
    (σ := fun _ => τ) (ρ := fun _ => 0) (.of_forall fun _ => right_mem_Icc.mpr hτ.1)
    (.of_forall fun _ => left_mem_Icc.mpr hτ.1)
  · have ht := (slabMap_mem Q.pos.le p).1
    exact h.contDiff_along (hF.smooth _ ht)
      ((Q.charts.arcPoint_smooth ht h v (slabMap S p).2).of_le (by simp))
  have hσ' : σ ∈ Icc 0 (roundAngle α ν) := ⟨hσ.1,hσ.2.trans hτ.2⟩
  have hG : Measurable fun p => angleSize F (h.arc σ) (slabMap S p) +
      2*A*b*gradSize Q.toBufferSlab F (h.arc σ) (slabMap S p) :=
    (hF.angleSize_borel Q.pos.le _).add ((hF.gradSize_borel Q.pos.le Q.toBufferSlab _).const_mul _)
  refine (Q.projected_norm hm (h.basis σ) (Q.arc_close h hd hσ') v v
    (G := fun q => angleSize F (h.arc σ) q + 2*A*b*gradSize Q.toBufferSlab F (h.arc σ) q) hG
    fun p hp hx hv => ?_).trans (mul_le_mul_right ?_ _)
  · obtain ⟨-,h1⟩ := Q.arc_geometry h hd hσ' hp hx hv
    have h2 := h1 v (by rw [sub_self,abs_zero,← hb]; positivity) (h.basis σ)
    refine ⟨h2,?_⟩
    simp only [slabMap_eq hp]
    have hr := Q.radii_order
    have h3 := Q.phase_bound (p := p) ⟨hp,mem_closedBall_zero_iff.mpr (by linarith)⟩ (h.arc σ)
    have h4 := Q.phase_bound (p := (p.1,Q.levelPoint (h.basis σ) v p))
      ⟨hp,mem_closedBall_zero_iff.mpr h2⟩ (h.arc σ)
    have h5 := Q.charts.arcPoint_deriv hp h v p.2 (τ := σ) (b := b)
      (by rw [hb]; linarith [abs_nonneg (Q.u (p.1,p.2,h.arc σ)),
        norm_nonneg (angularD (fun ν => Q.u (p.1,p.2,ν)) (h.arc σ))])
      (by rw [hb]; linarith [abs_nonneg (Q.u (p.1,Q.levelPoint (h.basis σ) v p,h.arc σ))])
    have h6 := h.hasDeriv_along (hF.smooth p.1 hp) (x := fun σ => Q.levelPoint (h.basis σ) v p)
      (((Q.charts.arcPoint_smooth hp h v p.2).differentiable (by simp) σ).hasDerivAt)
    rw [h6.deriv]
    refine (norm_add_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ ?_
    · refine ((angularD (F (p.1,Q.levelPoint (h.basis σ) v p)) (h.arc σ)).le_opNorm
        (h.basis σ 0)).trans_eq ?_
      rw [(h.basis σ).orthonormal.1 0,mul_one]
      rfl
    · exact (hF.fderiv_le hp Q.toBufferSlab (h.arc σ) _ _).trans
        (mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _))
  · refine (eLpNorm_add_le (slab_strong (hF.angleSize_borel Q.pos.le _) _ _ _)
      (slab_strong ((hF.gradSize_borel Q.pos.le Q.toBufferSlab _).const_mul _) _ _ _)
      one_le_two).trans ?_
    have hc : 0 ≤ 2*A*b := by positivity
    have h1 := eLpNorm_const_smul_le (𝕜 := ℝ) (c := 2*A*b) (p := 2)
      (f := gradSize Q.toBufferSlab F (h.arc σ))
      (μ := (Q.timeFace m v (h.arc σ)).restrict (Icc 0 S ×ˢ closedBall 0 (radiusTwo A Λ R)))
    rw [Real.enorm_of_nonneg hc] at h1
    refine (add_le_add_right h1 _).trans ?_
    refine le_trans ?_ (mul_le_mul_right (hM σ hσ') _)
    rw [ENNReal.ofReal_add zero_le_one hc,ENNReal.ofReal_one,add_mul,one_mul,mul_add]
    exact add_le_add le_add_self le_self_add

/-- Step 3, the return along the label coordinate. -/
theorem label_step {M : ℝ≥0∞} (v : ℝ) {d : ℝ}
    (he : d = Real.pi/2 * (BufferSlab.phaseConst A Λ I₀ (3*R) * ‖α.val - ν.val‖))
    (hM : ∀ s, Q.levelNorm m (radiusTwo A Λ R) s (h.arc τ)
      (gradSize Q.toBufferSlab F (h.arc τ)) ≤ M) :
    Q.levelNorm m (3*R) v α (fun p => F ((slabMap S p).1,Q.levelPoint (h.basis τ)
        (Q.u ((slabMap S p).1,(slabMap S p).2,h.arc τ)) (slabMap S p)) (h.arc τ) -
          F ((slabMap S p).1,Q.levelPoint (h.basis τ) v (slabMap S p)) (h.arc τ)) ≤
      ENNReal.ofReal (v + d - (v - d)) * (ENNReal.ofReal (√2*A^2) * (ENNReal.ofReal A * M)) := by
  have hA := zero_lt_one.trans_le Q.charts.one_le
  have hd0 : 0 ≤ d := by
    have := zero_lt_one.trans_le Q.constants_pos.1
    rw [he]
    positivity
  have := BufferSlab.timeFace_sigmaFinite hm Q.charts v α
  have hK : ∀ᵐ p ∂(Q.timeFace m v α).restrict (Icc 0 S ×ˢ closedBall 0 (3*R)),
      p.1 ∈ Icc 0 S ∧ ‖p.2‖ ≤ 3*R ∧ Q.u (p.1,p.2,α) = v := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_closedBall),
      ae_restrict_of_ae (BufferSlab.timeFace_ae hm)] with p hp hp'
    exact ⟨hp.1,mem_closedBall_zero_iff.mp hp.2,hp'.2⟩
  refine curve_norm (Φ := fun s p => F ((slabMap S p).1,
      Q.levelPoint (h.basis τ) s (slabMap S p)) (h.arc τ)) (fun p => ?_)
    (fun s => Q.projected_borel hF (h.basis τ) s) (fun s hs => ?_)
    (σ := fun p => Q.u ((slabMap S p).1,(slabMap S p).2,h.arc τ)) (ρ := fun _ => v)
    (hK.mono fun p hp => ?_) (.of_forall fun _ => ⟨by linarith,by linarith⟩)
  · have ht := (slabMap_mem Q.pos.le p).1
    exact (hF.slice_smooth ht (h.arc τ)).comp
      ((Q.charts.levelPoint_contDiff (h.basis τ) ht (slabMap S p).2).of_le (by simp))
  · refine (Q.projected_norm hm (h.basis τ) (Q.arc_close h hd hτ) v s
      (G := fun q => A*gradSize Q.toBufferSlab F (h.arc τ) q)
      ((hF.gradSize_borel Q.pos.le Q.toBufferSlab _).const_mul A)
      fun p hp hx hv => ?_).trans (mul_le_mul_right ?_ _)
    · obtain ⟨-,h1⟩ := Q.arc_geometry h hd hτ hp hx hv
      refine ⟨h1 s (by rw [← he]; exact abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩) _,?_⟩
      simp only [slabMap_eq hp]
      obtain ⟨w,h2,h3⟩ := Q.charts.levelPoint_deriv (h.basis τ) hp s p.2
      have h4 := ((hF.slice_smooth hp (h.arc τ)).differentiable one_ne_zero
        (Q.levelPoint (h.basis τ) s p)).hasFDerivAt.comp_hasDerivAt s h2
      refine (congrArg norm h4.deriv).trans_le ?_
      exact (hF.fderiv_le hp Q.toBufferSlab (h.arc τ) _ _).trans
        (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))
    · have h1 := eLpNorm_const_smul_le (𝕜 := ℝ) (c := A) (p := 2)
        (f := gradSize Q.toBufferSlab F (h.arc τ))
        (μ := (Q.timeFace m s (h.arc τ)).restrict (Icc 0 S ×ˢ closedBall 0 (radiusTwo A Λ R)))
      rw [Real.enorm_of_nonneg hA.le] at h1
      exact h1.trans (mul_le_mul_right (hM s) _)
  · obtain ⟨h1,-⟩ := Q.arc_geometry h hd hτ hp.1 hp.2.1 hp.2.2
    rw [← he,abs_le] at h1
    rw [slabMap_eq hp.1]
    exact ⟨by linarith [h1.1],by linarith [h1.2]⟩

/-- The comparison of the angle `γ(τ)` with the initial angle. -/
theorem arc_bound {M : ℝ≥0∞} (v : ℝ) (hM : ∀ σ ∈ Icc 0 (roundAngle α ν), ∀ s,
      Q.levelNorm m (radiusTwo A Λ R) s (h.arc σ) (gradSize Q.toBufferSlab F (h.arc σ)) +
        Q.levelNorm m (radiusTwo A Λ R) s (h.arc σ) (angleSize F (h.arc σ)) ≤ M) :
    Q.levelNorm m (3*R) v α (fun p => F p (h.arc τ) - F p α) ≤
      ENNReal.ofReal (freezeConst A Λ I₀ R * ‖α.val - ν.val‖) * M := by
  obtain ⟨d,he⟩ : ∃ d, d = Real.pi/2 * (BufferSlab.phaseConst A Λ I₀ (3*R) * ‖α.val - ν.val‖) :=
    ⟨_,rfl⟩
  have h1 := Q.label_step hm hF h hd hτ v he fun s => le_self_add.trans (hM τ hτ s)
  have h2 := Q.arc_step hm hF h hd hτ v fun σ hσ => hM σ hσ v
  have h3 := (h.short_subarc (left_mem_Icc.mpr h.angle.1.le) (right_mem_Icc.mpr h.angle.1.le)).2.1
  rw [h.arc_zero,h.arc_end,zero_sub,abs_neg,abs_of_pos h.angle.1] at h3
  have hself (θ : Sphere) (a : AngularBasis θ) (p : ℝ × Space) :
      Q.levelPoint a (Q.u ((slabMap S p).1,(slabMap S p).2,θ)) (slabMap S p) = (slabMap S p).2 :=
    Q.charts.levelPoint_self a (slabMap_mem Q.pos.le p).1 _
  simp only [hself] at h1
  have h4 : (fun p => F p (h.arc τ) - F p α) =ᵐ[(Q.timeFace m v α).restrict
      (Icc 0 S ×ˢ closedBall 0 (3*R))] (fun p => F ((slabMap S p).1,(slabMap S p).2) (h.arc τ) -
        F ((slabMap S p).1,Q.levelPoint (h.basis τ) v (slabMap S p)) (h.arc τ)) +
      fun p => F ((slabMap S p).1,Q.levelPoint (h.basis τ) v (slabMap S p)) (h.arc τ) -
          F ((slabMap S p).1,Q.levelPoint (h.basis 0) v (slabMap S p)) (h.arc 0) := by
    filter_upwards [ae_restrict_of_ae (BufferSlab.timeFace_ae (B := Q.toBufferSlab)
      (v := v) (θ := α) hm)] with p hp
    have h5 := hself (h.arc 0) (h.basis 0) p
    have h6 : Q.u (p.1,p.2,h.arc 0) = v := by
      rw [h.arc_zero]
      exact hp.2
    rw [slabMap_eq hp.1,h6] at h5
    rw [Pi.add_apply,slabMap_eq hp.1,h5,h.arc_zero,sub_add_sub_cancel]
  refine (eLpNorm_congr_ae h4).trans_le ((eLpNorm_add_le
    (((hF.global_borel Q.pos.le _).sub (Q.projected_borel hF _ v)).aestronglyMeasurable)
    (((Q.projected_borel hF _ v).sub (Q.projected_borel hF _ v)).aestronglyMeasurable)
    one_le_two).trans ((add_le_add h1 h2).trans ?_))
  have hA := Q.charts.one_le
  have hA0 := zero_lt_one.trans_le hA
  obtain ⟨b,hb⟩ : ∃ b, b = BufferSlab.phaseConst A Λ I₀ (3*R) := ⟨_,rfl⟩
  obtain ⟨δ,hδ⟩ : ∃ δ, δ = ‖α.val - ν.val‖ := ⟨_,rfl⟩
  have hb0 : 0 < b := hb ▸ zero_lt_one.trans_le Q.constants_pos.1
  have hδ0 : 0 < δ := hδ ▸ h.pos
  rw [freezeConst,← hb,← hδ]
  rw [← hb,← hδ] at he
  rw [← hδ] at h3
  have hp := Real.pi_pos
  have hd0 : 0 ≤ d := he ▸ by positivity
  have hk {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ENNReal.ofReal x * (ENNReal.ofReal y *
      (ENNReal.ofReal z * M)) = ENNReal.ofReal (x*y*z) * M := by
    rw [ENNReal.ofReal_mul (mul_nonneg hx hy),ENNReal.ofReal_mul hx,mul_assoc,mul_assoc]
  have hτ0 : 0 ≤ τ - 0 := by linarith [hτ.1]
  rw [hk (by linarith) (by positivity),hk hτ0 (by positivity),← add_mul,
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by linarith) (by positivity)) hA0.le)
      (mul_nonneg (mul_nonneg hτ0 (by positivity)) (by positivity))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h6 : √2 * Real.pi ≤ 5 := by
    have h7 : √2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    nlinarith [Real.pi_lt_d2]
  have h7 : (τ - 0) * (√2*A^2)*(1+2*A*b) ≤ Real.pi/2*δ*(√2*A^2)*(1+2*A*b) := by
    rw [sub_zero]
    gcongr
    exact hτ.2.trans h3
  have h8 : √2*Real.pi*(δ*(A^2/2+2*A^3*b)) ≤ 5*(δ*(A^2/2+2*A^3*b)) :=
    mul_le_mul_of_nonneg_right h6 (by positivity)
  have h9 : 5*(δ*(A^2/2+2*A^3*b)) ≤ (3*A^3+13*A^4*b)*δ := by
    have h10 : A^2 ≤ A^3 := pow_le_pow_right₀ hA (by norm_num)
    have h11 : A^3*b ≤ A^4*b := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hA (by norm_num)) hb0.le
    have h12 : 5*(A^2/2+2*A^3*b) ≤ 3*A^3+13*A^4*b := by nlinarith [pow_pos hA0 2,pow_pos hA0 3]
    calc 5*(δ*(A^2/2+2*A^3*b)) = 5*(A^2/2+2*A^3*b)*δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h12 hδ0.le
  refine (add_le_add_right h7 _).trans (le_trans (le_of_eq ?_) (h8.trans h9))
  rw [he]
  ring

end BufferInput
end Curvature.Optical.Buffer
