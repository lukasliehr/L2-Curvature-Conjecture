import Curvature.Optical.Buffer.SamePhase

/-!
# Buffers on subintervals

For `st:a19-optical-buffer:original`. On `[s₀,s₁] ⊆ [0,S]` the optical labels, the cutoffs and
the radii of the whole slab satisfy every claim of `st:a19-optical-buffer:geometry`. The cutoff is a
fixed function of the labels, which gives the disk, the area and the derivatives at `s₀`. For the
support a point at time `s₀` is moved along its ray to time zero, where the optical map preserves
the norm outside `B_{3/2}`. The faces are restricted in time and are null on a singleton.
-/

open Filter Set Manifold MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ)
open NormalizedPhase (AngularBasis join label labelIso)
open PhaseSlab (sectionArea face roundH)
open Dispersive (angularD)

section Mono

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {I J : Set ℝ}

theorem smooth_mono {f : ℝ × E → F} (h : Slab.Smooth I f) (hJ : J ⊆ I) : Slab.Smooth J f :=
  fun z hz => by
    obtain ⟨U,g,ho,hU,hg,he⟩ := h z ⟨hJ hz.1,hz.2⟩
    exact ⟨U,g,ho,hU,hg,he.filter_mono (nhdsWithin_mono _ fun w hw => ⟨hJ hw.1,hw.2⟩)⟩

end Mono

/-- The optical map of the affine phase preserves the norm. -/
theorem affine_norm {w : Space × Sphere → ℝ} {x : Space} {θ : Sphere}
    (h : ∀ ν : Sphere, w (x,ν) = ⟪x,(ν : Space)⟫) : ‖phaseMap w θ x‖ = ‖x‖ := by
  have ha (v : planeAt θ) : angular w θ x v = ⟪x,(v : Space)⟫ :=
    PreparedInitial.angular_exterior (K := {x}ᶜ)
      (fun y hy ν => by rw [show y = x from not_not.mp hy]; exact h ν) (fun hx => hx rfl) θ v
  have hθ : ‖(θ : Space)‖ = 1 := norm_eq_of_mem_sphere θ
  have hm (v : Space) (hv : v ∈ planeAt θ) : ⟪(θ : Space),v⟫ = 0 := by
    rwa [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
  let v : planeAt θ := ⟨x - ⟪x,(θ : Space)⟫ • (θ : Space),by
    rw [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,hθ,real_inner_comm]
    ring⟩
  have hx : x = ⟪x,(θ : Space)⟫ • (θ : Space) + v := (add_sub_cancel _ _).symm
  have hL : angular w θ x = InnerProductSpace.toDual ℝ (planeAt θ) v := by
    ext e
    rw [ha,InnerProductSpace.toDual_apply_apply]
    change _ = ⟪(v : Space),(e : Space)⟫
    conv_lhs => rw [hx,inner_add_left,real_inner_smul_left,hm e e.2,mul_zero,zero_add]
  have hs : ‖x‖^2 = ⟪x,(θ : Space)⟫^2 + ‖v‖^2 := by
    conv_lhs => rw [hx,norm_add_sq_real,real_inner_smul_left,hm v v.2,norm_smul,hθ,
      Real.norm_eq_abs,mul_one,sq_abs,mul_zero,mul_zero,add_zero]
    rfl
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [phaseMap_norm_sq,h,hL,LinearIsometryEquiv.norm_map,hs,Real.norm_eq_abs,sq_abs]

namespace BufferSlab.Charts

variable {S Λ A ρ : ℝ} {B : BufferSlab S Λ} (h : B.Charts A) {t : ℝ} (θ : Sphere)
include h

section Support

variable (ht : t ∈ Icc 0 S) (hρ : 0 < ρ)
include ht hρ

/-- On the support of the cutoff at any time of the slab the labels lie in the closed ball of radius
`2ρ` about `Ψ_{0,ω}(0)`. -/
theorem support_labels {x : Space} (hx : x ∈ tsupport fun x => B.transportCut ρ θ (t,x)) :
    ‖Ψ B.u t θ x - Ψ B.u 0 θ 0‖ ≤ 2*ρ := by
  let a : AngularBasis θ := PhaseSlab.planeBasis θ
  have hc : Continuous fun x => B.opticalCoord a (t,x) :=
    ((h.opticalCoord_smooth a).spatial ht).continuous
  have hs : IsClosed {x : Space | ‖B.opticalCoord a (t,x) - B.opticalCoord a (0,0)‖ ≤ 2*ρ} :=
    isClosed_le (hc.sub continuous_const).norm continuous_const
  rw [← B.opticalCoord_sub a (t,x) (0,0)]
  have hi : (Function.support fun x => B.transportCut ρ θ (t,x)) ⊆
      {x : Space | ‖B.opticalCoord a (t,x) - B.opticalCoord a (0,0)‖ ≤ 2*ρ} := fun x hx =>
    not_lt.mp fun hn => hx ((B.transportCut_coord ρ a (t,x)).trans (radialCut_zero hρ hn))
  exact closure_minimal hi hs hx

/-- The covector labels of the support lie in the disk of radius `2ρ` about the cotangent projection
of `Ψ_{0,ω}(0)`. -/
theorem support_disk {x : Space} (hx : x ∈ tsupport fun x => B.transportCut ρ θ (t,x)) :
    ‖(Ψ B.u t θ x).snd - (Ψ B.u 0 θ 0).snd‖ ≤ 2*ρ := by
  refine le_trans ?_ (h.support_labels θ ht hρ hx)
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (Ψ B.u t θ x - Ψ B.u 0 θ 0)
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg (Ψ B.u t θ x - Ψ B.u 0 θ 0)))
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq h1.symm

/-- On every section of the slab the support has area at most `16A²ρ²`. -/
theorem support_area (v : ℝ) : sectionArea B.phase t v θ
    (tsupport fun x => B.transportCut ρ θ (t,x)) ≤ ENNReal.ofReal (16*A^2*ρ^2) := by
  have hA : 0 < A := zero_lt_one.trans_le h.one_le
  let a : AngularBasis θ := PhaseSlab.planeBasis θ
  let y₀ : EuclideanSpace ℝ (Fin 2) := (join.symm (B.opticalCoord a (0,0))).2
  have hU : MeasurableSet (tsupport fun x => B.transportCut ρ θ (t,x)) :=
    (isClosed_tsupport _).measurableSet
  have hs : ∀ y, B.chart a (t,(v,y)) ∈ (tsupport fun x => B.transportCut ρ θ (t,x)) →
      y ∈ closedBall y₀ (2*ρ) := fun y hy => by
    have h1 := h.support_labels θ ht hρ hy
    rw [← B.opticalCoord_sub a (t,_) (0,0),h.opticalCoord_chart a ht] at h1
    rw [mem_closedBall_iff_norm]
    refine le_trans ?_ h1
    have h2 := NormalizedPhase.join_norm (join.symm (join (v,y) - B.opticalCoord a (0,0)))
    rw [ContinuousLinearEquiv.apply_symm_apply,map_sub,
      ContinuousLinearEquiv.symm_apply_apply] at h2
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq h2.symm
  rw [← lintegral_indicator_one hU,h.lintegral_section a ht v (measurable_one.indicator hU)]
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (A^2) * (closedBall y₀ (2*ρ)).indicator 1 y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : B.chart a (t,(v,y)) ∈ (tsupport fun x => B.transportCut ρ θ (t,x))
        · rw [indicator_of_mem hy,indicator_of_mem (hs y hy)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (h.areaDensity_bounds a ht (v,y)).2.2) le_rfl
        · rw [indicator_of_notMem hy,mul_zero]
          exact bot_le
    _ = ENNReal.ofReal (A^2) * (ENNReal.ofReal (2*ρ) ^ 2 * ENNReal.ofReal Real.pi) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator_one isClosed_closedBall.measurableSet,
          EuclideanSpace.volume_closedBall_fin_two]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_left Real.pi_le_four (by positivity : 0 ≤ A^2*ρ^2)]

/-- If the phase is affine at time zero outside `B_{3/2}`, the support at any time of the slab lies
in the ball of radius `2aρ`, `a = A√Λ`. -/
theorem support_ball (hA : 2 ≤ A) (hρ' : 2*(A*√Λ) ≤ ρ)
    (ha : ∀ x : Space, 3/2 ≤ ‖x‖ → ∀ ν : Sphere, B.u (0,x,ν) = ⟪x,(ν : Space)⟫) :
    (tsupport fun x => B.transportCut ρ θ (t,x)) ⊆ closedBall (0:Space) (2*(A*√Λ)*ρ) :=
  fun x hx => by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  have h1 : 1 ≤ √Λ := Real.one_le_sqrt.mpr B.one_le_Λ
  have h2 : 2*√Λ ≤ A*√Λ := mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _)
  have hn {x : Space} (hx : 3/2 ≤ ‖x‖) : ‖Ψ B.u 0 θ x‖ = ‖x‖ := affine_norm (ha x hx)
  obtain ⟨y,hy⟩ : ∃ y, y = Ψ B.u t θ x := ⟨_,rfl⟩
  have hc : ‖Ψ B.u 0 θ 0‖ ≤ 2*(A*√Λ) + 2 := by
    have h3 : ‖(2:ℝ) • (θ : Space)‖ = 2 := by
      rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_of_nonneg zero_le_two]
    have h4 := hn (x := (2:ℝ) • (θ : Space)) (by rw [h3]; norm_num)
    have h5 := h.lipschitz h0 θ 0 ((2:ℝ) • (θ : Space))
    rw [zero_sub,norm_neg,h3] at h5
    have h6 := norm_sub_norm_le (Ψ B.u 0 θ 0) (Ψ B.u 0 θ ((2:ℝ) • (θ : Space)))
    linarith
  have hY : ‖y‖ ≤ 2*ρ + (2*(A*√Λ) + 2) := by
    have h3 := h.support_labels θ ht hρ hx
    rw [← hy] at h3
    have h4 := norm_sub_norm_le y (Ψ B.u 0 θ 0)
    linarith
  have hX : ‖B.X θ (0,y)‖ ≤ 2*ρ + (2*(A*√Λ) + 2) := by
    rcases le_total (3/2) ‖B.X θ (0,y)‖ with h3 | h3
    · rw [← hn h3,h.right θ h0]
      exact hY
    · linarith
  have hd := h.X_sub θ ht y
  rw [hy,h.left θ ht x,← hy] at hd
  have h3 : √Λ * t ≤ √Λ := mul_le_of_le_one_right (Real.sqrt_nonneg _) (ht.2.trans B.S_le)
  have h4 := norm_sub_norm_le x (B.X θ (0,y))
  rw [mem_closedBall_zero_iff]
  nlinarith

end Support
end BufferSlab.Charts

/-- The face measures give no mass to a single time. -/
theorem face_singleton {S Λ : ℝ} (B : BufferSlab S Λ) (s v : ℝ) (θ : Sphere) :
    (face B.phase v θ).restrict (Icc s s ×ˢ univ) = 0 := by
  have hm : MeasurableSet (Icc s s ×ˢ (univ : Set Space)) := measurableSet_Icc.prod .univ
  rw [Measure.restrict_eq_zero,← lintegral_indicator_one hm,
    PhaseSlab.lintegral_face _ (measurable_one.indicator hm)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [Measure.ae_ne _ s] with t ht
  refine (lintegral_congr fun x => ?_).trans lintegral_zero
  exact indicator_of_notMem (fun h => ht (le_antisymm h.1.2 h.1.1)) _

namespace BufferInput

variable {S Λ A I₀ C η R : ℝ} (Q : BufferInput S Λ A I₀ C η R)

/-- The claims of the geometry proposition on the time interval `[s₀,s₁]`, for the optical labels,
the cutoffs and the radii of the whole slab. The claims at the initial time are made at `s₀` and the
faces are restricted to `[s₀,s₁]`. They are null if `s₀ = s₁`. -/
structure OnInterval (s₀ s₁ : ℝ) : Prop where
  times : Icc s₀ s₁ ⊆ Icc 0 S
  chart : ∀ θ, SliceDiffeo (Icc s₀ s₁) (fun p : ℝ × Space => Ψ Q.u p.1 θ p.2) (Q.X θ)
  rays : ∀ θ y, ∀ t ∈ Icc s₀ s₁, HasDerivWithinAt (fun s => Q.X θ (s,y))
    (Q.velocity θ (t,Q.X θ (t,y))) (Icc s₀ s₁) t
  balls : ∀ t ∈ Icc s₀ s₁, ∀ θ, IsOpen (Q.opticalBall t θ) ∧
    thickening 1 (Ψ Q.u t θ '' closedBall 0 (3*R)) ⊆ Q.opticalBall t θ ∧
    Ψ Q.u t θ ⁻¹' Q.opticalBall t θ ⊆ closedBall 0 (radiusOne A Λ R)
  cut_smooth : ∀ θ, Slab.Smooth (Icc s₀ s₁) (Q.rayCut θ)
  cut_one : ∀ θ, ∀ p ∈ Icc s₀ s₁ ×ˢ closedBall (0:Space) (radiusTwo A Λ R), Q.rayCut θ p = 1
  cut_rays : ∀ θ y, ∀ t ∈ Icc s₀ s₁, Q.rayCut θ (t,Q.X θ (t,y)) = Q.rayCut θ (s₀,Q.X θ (s₀,y))
  support : ∀ θ, (tsupport fun x => Q.rayCut θ (s₀,x)) ⊆
    closedBall 0 (2*(A*√Λ)*BufferSlab.cutRadius A Λ (radiusTwo A Λ R))
  disk : ∀ θ, ∀ x ∈ tsupport fun x => Q.rayCut θ (s₀,x),
    ‖(Ψ Q.u s₀ θ x).snd - (Ψ Q.u 0 θ 0).snd‖ ≤ 2*BufferSlab.cutRadius A Λ (radiusTwo A Λ R)
  area : ∀ θ v, sectionArea Q.phase s₀ v θ (tsupport fun x => Q.rayCut θ (s₀,x)) ≤
    ENNReal.ofReal (16*A^2*BufferSlab.cutRadius A Λ (radiusTwo A Λ R)^2)
  derivatives : ∀ θ (a : AngularBasis θ), ∀ t ∈ Icc s₀ s₁, ∀ v y,
    ‖fderiv ℝ (fun y => Q.rayCut θ (t,Q.chart a (t,(v,y)))) y‖ ≤
        4*bound 1/BufferSlab.cutRadius A Λ (radiusTwo A Λ R) ∧
      ‖fderiv ℝ (fderiv ℝ fun y => Q.rayCut θ (t,Q.chart a (t,(v,y)))) y‖ ≤
        (2*bound 1 + 16*bound 2)/BufferSlab.cutRadius A Λ (radiusTwo A Λ R)^2
  spatial : ∀ t ∈ Icc s₀ s₁, ∀ x, Q.slab.length (t,x)
    (Q.slab.grad (t,x) fun q => bufferCut A Λ R q.2) ≤ bufferSlope A Λ R
  phase : ∀ p ∈ Icc s₀ s₁ ×ˢ closedBall (0:Space) (radiusTwo A Λ R), ∀ θ,
    |Q.u (p.1,p.2,θ)| + ‖angularD (fun ν => Q.u (p.1,p.2,ν)) θ‖ +
      ‖roundH (fun ν => Q.u (p.1,p.2,ν)) θ‖ ≤ BufferSlab.phaseConst A Λ I₀ (3*R)
  sections : ∀ v θ, ∀ t ∈ Icc s₀ s₁,
    eLpNorm (fun x => SliceFrame.size Q.frame.spatial (t,x)) 2
        ((sectionArea Q.phase t v θ).restrict (closedBall 0 (radiusTwo A Λ R))) +
      eLpNorm (fun x => SliceFrame.size Q.frame.temporal (t,x)) 2
        ((sectionArea Q.phase t v θ).restrict (closedBall 0 (radiusTwo A Λ R))) ≤
      ENNReal.ofReal (traceConst A Λ C R * η)
  faces : ∀ v θ, eLpNorm (SliceFrame.size Q.frame.spatial) 2
        ((face Q.phase v θ).restrict (Icc s₀ s₁ ×ˢ closedBall 0 (radiusTwo A Λ R))) +
      eLpNorm (SliceFrame.size Q.frame.temporal) 2
        ((face Q.phase v θ).restrict (Icc s₀ s₁ ×ˢ closedBall 0 (radiusTwo A Λ R))) ≤
      ENNReal.ofReal (traceConst A Λ C R * η)
  singleton : s₀ = s₁ → ∀ v θ, (face Q.phase v θ).restrict (Icc s₀ s₁ ×ˢ univ) = 0

/-- The buffers of the whole slab work on `[s₀,s₁]` if the phase is affine at time zero outside
`B_{3/2}` and `A ≥ 2`. -/
theorem onInterval (hA : 2 ≤ A)
    (ha : ∀ x : Space, 3/2 ≤ ‖x‖ → ∀ ν : Sphere, Q.u (0,x,ν) = ⟪x,(ν : Space)⟫) {s₀ s₁ : ℝ}
    (h0 : 0 ≤ s₀) (hs : s₀ ≤ s₁) (h1 : s₁ ≤ S) : Q.OnInterval s₀ s₁ := by
  have hI : Icc s₀ s₁ ⊆ Icc 0 S := Icc_subset_Icc h0 h1
  have hl : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr hs
  have hr := Q.radii_order
  have hρ : 0 < BufferSlab.cutRadius A Λ (radiusTwo A Λ R) := Q.charts.cutRadius_pos hr.2.2.2
  have hK : Icc s₀ s₁ ×ˢ closedBall (0:Space) (radiusTwo A Λ R) ⊆
      Icc 0 S ×ˢ closedBall 0 (radiusTwo A Λ R) := prod_mono hI Subset.rfl
  have hc (θ : Sphere) := Q.charts.slices θ
  have hρ' : 2*(A*√Λ) ≤ BufferSlab.cutRadius A Λ (radiusTwo A Λ R) := by
    have h2 : 0 ≤ A*√Λ := mul_nonneg (zero_le_two.trans hA) (Real.sqrt_nonneg _)
    have h3 : 2 ≤ radiusTwo A Λ R + √Λ := by linarith [Real.sqrt_nonneg Λ]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left h3 h2)
  refine {
    times := hI
    chart := fun θ => ⟨smooth_mono (hc θ).smooth hI,smooth_mono (hc θ).inverse_smooth hI,
      fun t ht => (hc θ).left t (hI ht),fun t ht => (hc θ).right t (hI ht)⟩
    rays := fun θ y t ht => (Q.charts.X_deriv θ (hI ht) y).mono hI
    balls := fun t ht θ => Q.opticalBall_spec (hI ht) θ
    cut_smooth := fun θ => smooth_mono (Q.rayCut_spec θ).2.1 hI
    cut_one := fun θ p hp => (Q.rayCut_spec θ).2.2.2 p (hK hp)
    cut_rays := fun θ y t ht => ?_
    support := fun θ => Q.charts.support_ball θ (hI hl) hρ hA hρ' ha
    disk := fun θ x hx => Q.charts.support_disk θ (hI hl) hρ hx
    area := fun θ v => Q.charts.support_area θ (hI hl) hρ v
    derivatives := fun θ a t ht v y => Q.charts.transportCut_derivatives a hρ (hI ht) v y
    spatial := fun t ht x => Q.bufferCut_spec.2.2.2.2.2 t (hI ht) x
    phase := fun p hp θ => Q.phase_bound (hK hp) θ
    sections := fun v θ t ht => (Q.trace_bounds v θ).1 t (hI ht)
    faces := fun v θ => (add_le_add
      (eLpNorm_mono_measure _ (Measure.restrict_mono hK le_rfl))
      (eLpNorm_mono_measure _ (Measure.restrict_mono hK le_rfl))).trans (Q.trace_bounds v θ).2
    singleton := fun h v θ => h ▸ face_singleton Q.toBufferSlab s₀ v θ }
  change profile (‖Ψ Q.u t θ (Q.X θ (t,y)) - _‖^2/_) =
    profile (‖Ψ Q.u s₀ θ (Q.X θ (s₀,y)) - _‖^2/_)
  rw [Q.charts.right θ (hI ht),Q.charts.right θ (hI hl)]

end BufferInput

namespace PreparedBuffer

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : Preparation p} {S h η I₀ : ℝ}
    (D : PreparedBuffer P S h η I₀)

/-- The buffers of a prepared slab restrict to every closed nonempty subinterval of `[0,S]`. -/
theorem onInterval {s₀ s₁ : ℝ} (h0 : 0 ≤ s₀) (hs : s₀ ≤ s₁) (h1 : s₁ ≤ S) :
    D.input.OnInterval s₀ s₁ :=
  D.input.onInterval le_rfl (fun _ hx ν => D.seed_affine hx ν) h0 hs h1

end PreparedBuffer
end Curvature.Optical.Buffer
