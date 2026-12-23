import Curvature.Optical.FixedFace.Broad.FaceSizes

/-!
# Continuity of the lengths of the angular derivatives

For the Borel magnitudes of `st:fd114-1:face`. The adapted frame of the slab is smooth and
orthonormal for the observer metric, so observer lengths of continuous fields are continuous up to
the caps. At a fixed angle the fields `W = d_ωN`, `d_ωb`, `𝔡χ`, `𝔡ζ`, their projected derivatives
and the full derivatives of χ, ζ and d are smooth on the slab.
-/

open Filter Function Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere ChartPlane)
open Bel (ChartPoint ChartSpace)
open Bel.Null (Index axis)
open Chart (Form)
open PhaseSlab (observer observer_apply vsize vsize_sq vsize_flat)

variable {S Λ η : ℝ} {B : Lapse.Data S Λ η} {r : ℕ}

section Observer

/-- The adapted frame is orthonormal for the observer metric. -/
theorem frame_observer {p : ChartPoint} (hp : p ∈ Lapse.slab S) :
    Observer.OrthoFrame (observer B.product p).toBilinForm (B.frame p) := fun i j => by
  have h (k : Fin 4) : B.metric p (B.T p) (B.frame p k) = if (0 : Fin 4) = k then -1 else 0 := by
    have h₀ : B.T p = B.e 0 p := (B.e_zero hp).symm
    rw [h₀]
    exact B.frame_pair hp 0 k
  change B.metric p (B.frame p i) (B.frame p j) +
    2 * (B.metric p (B.T p) (B.frame p i) * B.metric p (B.T p) (B.frame p j)) = _
  rw [h,h,show B.metric p (B.frame p i) (B.frame p j) = _ from B.frame_pair hp i j]
  fin_cases i <;> fin_cases j <;> norm_num [Connection.sign]

/-- Observer lengths of continuous tensors are continuous. -/
theorem size_continuousOn {F : ChartPoint → ChartPoint [×r]→L[ℝ] ℝ}
    (hF : ContinuousOn F (Lapse.slab S)) :
    ContinuousOn (fun p => PhaseSlab.size B.product p (F p)) (Lapse.slab S) := by
  have hs : ContinuousOn (fun p => ∑ I : Fin r → Fin 4, ‖F p fun i => B.e (I i) p‖ ^ 2)
      (Lapse.slab S) := by
    refine continuousOn_finsetSum _ fun I _ => (ContinuousOn.norm ?_).pow 2
    exact hF.eval (continuousOn_pi.mpr fun i => (B.e_smooth (I i)).continuousOn)
  refine hs.sqrt.congr fun p hp => ?_
  rw [← Real.sqrt_sq (PhaseSlab.size_nonneg B.product (F p))]
  exact congrArg Real.sqrt (PhaseSlab.size_sq B.product hp.1 (frame_observer hp) (F p))

/-- The observer metric is continuous. -/
theorem observer_continuousOn : ContinuousOn (observer B.product) (Lapse.slab S) := by
  have h : ContinuousOn (fun p => B.metric p (B.T p)) (Lapse.slab S) :=
    (B.metric_smooth.clm_apply B.T_smooth).continuousOn
  have h₂ : ContinuousOn (fun p => (B.metric p (B.T p)).smulRight (B.metric p (B.T p)))
      (Lapse.slab S) := ((ContinuousLinearMap.smulRightL ℝ ChartPoint (ChartPoint →L[ℝ] ℝ)
        ).continuous.comp_continuousOn h).clm_apply h
  exact B.metric_smooth.continuousOn.add (h₂.const_smul (2:ℝ))

/-- Observer lengths of continuous vector fields are continuous. -/
theorem vsize_continuousOn {Y : ChartPoint → ChartPoint} (hY : ContinuousOn Y (Lapse.slab S)) :
    ContinuousOn (fun p => vsize B.product p (Y p)) (Lapse.slab S) :=
  ((observer_continuousOn.clm_apply hY).clm_apply hY).sqrt

theorem turnObserver_continuousOn {A₀ : ChartPoint → ChartPoint →L[ℝ] ChartPoint}
    (hA : ContinuousOn A₀ (Lapse.slab S)) :
    ContinuousOn (fun p => turnObserver B.product p (A₀ p)) (Lapse.slab S) :=
  size_continuousOn (two.continuous.comp_continuousOn (observer_continuousOn.clm_comp hA))

end Observer

namespace PhaseFields

variable (P : SpherePhase B.product) (θ : Sphere)

/-- Smooth vector fields of the normal product are smooth on the slab. -/
theorem vector_smooth {Y : ChartPoint → ChartPoint} (hY : SmoothVector B.times Y) :
    ContDiffOn ℝ ∞ Y (Lapse.slab S) :=
  ((hY (chartAt ChartSpace 0) (chart_mem_maximalAtlas _)).mono
    fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _,mem_univ _⟩).congr fun z _ => by
      change Y z = NormalSlab.frame (preferred z) z (Y z)
      rw [PositivePhase.frame_id]
      rfl

local notation "ψ" => chart_mem_maximalAtlas (I := 𝓘(ℝ,ChartPlane)) (n := ∞) θ
local notation "ω" => PositivePhase.preferred_angle (O := (univ : Set Sphere)) (mem_univ θ)

theorem L_smooth : ContDiffOn ℝ ∞ (fun p => P.L p θ) (Lapse.slab S) :=
  vector_smooth ((PositivePhase.comp_L ψ ω).regular ω)

theorem B_smooth : ContDiffOn ℝ ∞ (fun p => P.B p θ) (Lapse.slab S) :=
  vector_smooth ((PositivePhase.comp_B ψ ω).regular ω)

theorem N_smooth : ContDiffOn ℝ ∞ (fun p => P.N p θ) (Lapse.slab S) :=
  vector_smooth ((PositivePhase.comp_N ψ ω).regular ω)

theorem b_smooth : ContDiffOn ℝ ∞ (fun p => P.b p θ) (Lapse.slab S) :=
  function_smooth ((PositivePhase.comp_b ψ ω).regular ω)

theorem qn_smooth : ContDiffOn ℝ ∞ (fun p => (P.jet p θ).qn) (Lapse.slab S) :=
  function_smooth ((PositivePhase.comp_qn ψ ω).regular ω)

/-- The restriction `a_P` of the logarithmic lapse gradient is a smooth screen covector. -/
theorem v_tensor : P.ScreenTensor θ fun p => one (P.jet p θ).v where
  smooth := (PositivePhase.comp_v ψ ω).regular ω
  screen p hp := ContinuousMultilinearMap.ext fun m => congrArg (P.jet p θ).dn
    ((P.laws hp (mem_univ θ)).proj_proj (m 0))

variable (ϑ : TangentSpace 𝓘(ℝ,ChartPlane) θ)

theorem W_smooth : ContDiffOn ℝ ∞ (fun p => P.W p θ ϑ) (Lapse.slab S) :=
  vector_smooth ((PositivePhase.comp_W ψ ω ϑ).regular ω)

theorem bdot_smooth : ContDiffOn ℝ ∞ (fun p => P.bdot p θ ϑ) (Lapse.slab S) :=
  function_smooth ((PositivePhase.comp_bdot ψ ω ϑ).regular ω)

theorem dchi_smooth : ContDiffOn ℝ ∞ (fun p => two (P.dchi p θ ϑ)) (Lapse.slab S) :=
  tensor_smooth ((PositivePhase.comp_dchi ψ ω ϑ).regular ω)

theorem dzeta_smooth : ContDiffOn ℝ ∞ (fun p => one (P.dzeta p θ ϑ)) (Lapse.slab S) :=
  tensor_smooth ((PositivePhase.comp_dzeta ψ ω ϑ).regular ω)

/-- The spacetime derivative of W is smooth. -/
theorem covW_smooth :
    ContDiffOn ℝ ∞ (fun p => B.product.cov p fun q => P.W q θ ϑ) (Lapse.slab S) := by
  have h : (fun p => B.product.cov p fun q => P.W q θ ϑ) = B.derivative fun q => P.W q θ ϑ :=
    funext fun p => B.product_cov p _
  rw [h]
  exact B.derivative_smooth (W_smooth P θ ϑ)

/-- The projected derivative `C = 𝔡χ` is a smooth screen tensor. -/
theorem dchi_tensor : P.ScreenTensor θ fun p => two (P.dchi p θ ϑ) where
  smooth := (PositivePhase.comp_dchi ψ ω ϑ).regular ω
  screen _ hp := ContinuousMultilinearMap.ext fun m =>
    (PositivePhase.dchi_left hp (mem_univ θ) ϑ (m 0) _).trans
      (PositivePhase.dchi_right hp (mem_univ θ) ϑ _ (m 1))

/-- The projected derivative `Z = 𝔡ζ` is a smooth screen tensor. -/
theorem dzeta_tensor : P.ScreenTensor θ fun p => one (P.dzeta p θ ϑ) where
  smooth := (PositivePhase.comp_dzeta ψ ω ϑ).regular ω
  screen _ hp := ContinuousMultilinearMap.ext fun m => dzeta_proj hp (mem_univ θ) ϑ (m 0)

/-- The projected derivative of a tensor along the generator, a screen tensor. -/
theorem transport_screen (F : ChartPoint → ChartPoint [×r]→L[ℝ] ℝ) {p : ChartPoint}
    (hp : p ∈ Lapse.slab S) (X : ChartPoint) :
    AngularGeometry.pull (P.proj p θ) (P.DP θ F p X) = P.DP θ F p X :=
  ContinuousMultilinearMap.ext fun m => by
    rw [PositivePhase.DP,AngularGeometry.pull_apply,AngularGeometry.pull_apply,
      AngularGeometry.pull_apply]
    exact congrArg _ (funext fun i => (P.laws hp.1 (mem_univ θ)).proj_proj (m i))

theorem dchi_transport :
    P.ScreenTensor θ fun p => P.DP θ (fun q => two (P.dchi q θ ϑ)) p (P.L p θ) where
  smooth := ((PositivePhase.comp_dchi ψ ω ϑ).DP ω (PositivePhase.comp_L ψ ω)).regular ω
  screen _ hp := transport_screen P θ _ ⟨hp,mem_univ _⟩ _

theorem dzeta_transport :
    P.ScreenTensor θ fun p => P.DP θ (fun q => one (P.dzeta q θ ϑ)) p (P.L p θ) where
  smooth := ((PositivePhase.comp_dzeta ψ ω ϑ).DP ω (PositivePhase.comp_L ψ ω)).regular ω
  screen _ hp := transport_screen P θ _ ⟨hp,mem_univ _⟩ _

/-! ### Continuous lengths -/

variable {P θ} in
/-- Induced norms of smooth screen tensors are continuous. -/
theorem screen_continuousOn {F : ChartPoint → ChartPoint [×r]→L[ℝ] ℝ} (hF : P.ScreenTensor θ F) :
    ContinuousOn (fun p => P.size p θ (F p)) (Lapse.slab S) :=
  (size_continuousOn (tensor_smooth hF.smooth).continuousOn).congr fun p hp =>
    (size_screen hp.1 (mem_univ θ) (hF.screen p hp.1)).symm

/-- The length `|DY|` is continuous. -/
theorem turnSize_continuousOn {A₀ : ChartPoint → ChartPoint →L[ℝ] ChartPoint}
    (hA : ContinuousOn A₀ (Lapse.slab S)) :
    ContinuousOn (fun p => turnSize P p θ (A₀ p)) (Lapse.slab S) := by
  have hL := vsize_continuousOn (B := B) (hA.clm_apply (L_smooth P θ).continuousOn)
  have hB := vsize_continuousOn (B := B) (hA.clm_apply (B_smooth P θ).continuousOn)
  refine (((turnObserver_continuousOn (B := B) hA).pow 2).add
    (((hL.pow 2).add (hB.pow 2)).div_const 2)).sqrt.congr fun p hp => ?_
  obtain ⟨b,-,-,hb,-⟩ := observer_frame (P := P) hp.1 (mem_univ θ)
  refine Eq.symm ((Real.sqrt_eq_iff_eq_sq ?_ (turnSize_nonneg _)).mpr ?_)
  · exact add_nonneg (sq_nonneg _) (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      zero_le_two)
  · change turnObserver B.product p (A₀ p) ^ 2 + (vsize B.product p (A₀ p (P.L p θ)) ^ 2 +
      vsize B.product p (A₀ p (P.B p θ)) ^ 2) / 2 = _
    rw [turnSize_sq hp.1 (mem_univ θ) hb,turnObserver_sq hp.1 (mem_univ θ) hb]
    ring

/-- The projection of the slab is continuous. -/
theorem proj_continuousOn : ContinuousOn (fun p => P.proj p θ) (Lapse.slab S) := by
  have hg := B.metric_smooth.continuousOn
  have hf : ContinuousOn (fun p => (B.metric p).flip) (Lapse.slab S) :=
    (ContinuousLinearMap.flipₗᵢ ℝ ChartPoint ChartPoint ℝ).continuous.comp_continuousOn hg
  have hT := B.T_smooth.continuousOn
  have hN := (N_smooth P θ).continuousOn
  have hr {a : ChartPoint → ChartPoint →L[ℝ] ℝ} {Y : ChartPoint → ChartPoint}
      (ha : ContinuousOn a (Lapse.slab S)) (hY : ContinuousOn Y (Lapse.slab S)) :
      ContinuousOn (fun p => (a p).smulRight (Y p)) (Lapse.slab S) :=
    ((ContinuousLinearMap.smulRightL ℝ ChartPoint ChartPoint).continuous.comp_continuousOn
      ha).clm_apply hY
  exact (continuousOn_const.add (hr (hf.clm_apply hT) hT)).sub (hr (hf.clm_apply hN) hN)

/-- The norm of the section differential of a smooth function is continuous. -/
theorem slope_continuousOn {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S)) :
    ContinuousOn (fun p => P.size p θ (one (P.gradP θ f p))) (Lapse.slab S) := by
  have hd : ContinuousOn (fun p => diff B.times f p) (Lapse.slab S) :=
    (hf.fderivWithin B.unique (m := ∞) (by simp)).continuousOn
  have h : ContinuousOn (fun p => one (P.gradP θ f p)) (Lapse.slab S) :=
    one.continuous.comp_continuousOn (hd.clm_comp (proj_continuousOn P θ))
  refine (size_continuousOn h).congr fun p hp => (size_screen hp.1 (mem_univ θ) ?_).symm
  exact ContinuousMultilinearMap.ext fun m =>
    congrArg (diff B.times f p) ((P.laws hp.1 (mem_univ θ)).proj_proj (m 0))

/-! ### Full angular derivatives -/

variable {θ} in
theorem chi_turn {p : ChartPoint} (hp : p ∈ Lapse.slab S) :
    AngularGeometry.angular ChartPlane (fun θ' => two (P.jet p θ').chi) θ ϑ =
      two (AngularGeometry.angular ChartPlane (fun θ' => (P.jet p θ').chi) θ ϑ) := by
  have h := (chi_field P).fibre₂ (p := p) hp.1 (mem_univ θ)
  rw [h.two.angular ϑ hp.1 (mem_univ θ),h.angular ϑ hp.1 (mem_univ θ)]
  exact Patch.dot_map (Θ := ChartPlane) ϑ two h.smooth (PositivePhase.mem_point hp.1 (mem_univ θ))

variable {θ} in
theorem zeta_turn {p : ChartPoint} (hp : p ∈ Lapse.slab S) :
    AngularGeometry.angular ChartPlane (fun θ' => one (P.jet p θ').zeta) θ ϑ =
      one (AngularGeometry.angular ChartPlane (fun θ' => (P.jet p θ').zeta) θ ϑ) := by
  have h := (zeta_field P).fibre₁ (p := p) hp.1 (mem_univ θ)
  rw [h.one.angular ϑ hp.1 (mem_univ θ),h.angular ϑ hp.1 (mem_univ θ)]
  exact Patch.dot_map (Θ := ChartPlane) ϑ one h.smooth (PositivePhase.mem_point hp.1 (mem_univ θ))

variable {θ} in
/-- `𝔡χ` is the restriction of the full derivative to the screen. -/
theorem dchi_restrict {p : ChartPoint} (hp : p ∈ Lapse.slab S) (X Y : ChartPoint) :
    P.dchi p θ ϑ X Y = AngularGeometry.angular ChartPlane (fun θ' => (P.jet p θ').chi) θ ϑ
      (P.proj p θ X) (P.proj p θ Y) := by
  have h : (fun θ' => AngularGeometry.pull (P.proj p θ') (two (P.jet p θ').chi)) =
      fun θ' => two (P.jet p θ').chi :=
    funext fun θ' => (chi_field P).screen p hp.1 θ' (mem_univ θ')
  rw [PositivePhase.dchi,PositivePhase.dang₂,PositivePhase.dang,h,chi_turn P ϑ hp,untwo_apply]
  rfl

variable {θ} in
/-- `𝔡ζ` is the restriction of the full derivative to the screen. -/
theorem dzeta_restrict {p : ChartPoint} (hp : p ∈ Lapse.slab S) (X : ChartPoint) :
    P.dzeta p θ ϑ X = AngularGeometry.angular ChartPlane (fun θ' => (P.jet p θ').zeta) θ ϑ
      (P.proj p θ X) := by
  have h : (fun θ' => AngularGeometry.pull (P.proj p θ') (one (P.jet p θ').zeta)) =
      fun θ' => one (P.jet p θ').zeta :=
    funext fun θ' => (zeta_field P).screen p hp.1 θ' (mem_univ θ')
  rw [PositivePhase.dzeta,PositivePhase.dang₁,PositivePhase.dang,h,zeta_turn P ϑ hp,unone_apply]
  rfl

/-- The full derivative `d_ωχ` is smooth on the slab. -/
theorem chi_turn_smooth : ContDiffOn ℝ ∞ (fun p => two (AngularGeometry.angular ChartPlane
    (fun θ' => (P.jet p θ').chi) θ ϑ)) (Lapse.slab S) :=
  (tensor_smooth ((PositivePhase.Tensor.angular (T := fun p θ' => two (P.jet p θ').chi)
    (fun _ hθ => PositivePhase.comp_chi ψ hθ) ω ϑ).regular ω)).congr
      fun _ hp => (chi_turn P ϑ hp).symm

/-- The full derivative `d_ωζ` is smooth on the slab. -/
theorem zeta_turn_smooth : ContDiffOn ℝ ∞ (fun p => one (AngularGeometry.angular ChartPlane
    (fun θ' => (P.jet p θ').zeta) θ ϑ)) (Lapse.slab S) :=
  (tensor_smooth ((PositivePhase.Tensor.angular (T := fun p θ' => one (P.jet p θ').zeta)
    (fun _ hθ => PositivePhase.comp_zeta ψ hθ) ω ϑ).regular ω)).congr
      fun _ hp => (zeta_turn P ϑ hp).symm

/-- The derivative `d_ωd` is smooth on the slab. -/
theorem d_turn_smooth : ContDiffOn ℝ ∞ (fun p => AngularGeometry.angular ChartPlane
    (fun θ' => (P.jet p θ').d) θ ϑ) (Lapse.slab S) :=
  function_smooth ((PositivePhase.Scalar.angular (f := fun p θ' => (P.jet p θ').d)
    (fun _ hθ => PositivePhase.comp_d ψ hθ) ω ϑ).regular ω)

end PhaseFields

end Curvature.Optical.FixedFace
