import Curvature.Dispersive.TwoPoint.Pairing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# The angular gradient of the phase difference

Lemma `st:curved:gradient`. The angular derivative of the phase difference is integrated first
along the ray of the maximizing direction and then along the path in the terminal optical
coordinates.
-/

open Set Module Manifold MeasureTheory
open scoped Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Dispersive.TwoPoint

open Angular (Sphere Space planeAt)
open Coarea (vectorLength)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {u : M × Sphere → ℝ}
    {h : PhaseFamily (V := V) I g J t P j o u} (D : TwoPoint h)

/-- The size of the velocity of the terminal path and its distance to the aligned direction. -/
theorem velocity_aligned {ε δ : ℝ} (h₀ : 0 ≤ ε) (hε : ε ≤ 1/800) (hδ : δ ≤ 1/50) (θ : Sphere)
    (a : ℝ) {Q : Space →L[ℝ] TangentSpace I (D.curve θ a)}
    (hQ₀ : ∀ x, mvfderiv I t (D.curve θ a) (Q x) = 0)
    (hQ : ∀ x y, g (D.curve θ a) (Q x) (Q y) = ⟪x,y⟫)
    (hN : vectorLength g (h.N (D.curve θ a) θ - Q θ.val) ≤ δ)
    (h₂ : h.D2At ε (D.curve θ a) θ) (h₃ : h.D3At ε (D.curve θ a) θ) :
    vectorLength g (D.velocity θ a - Q θ.val) ≤ 1/40 ∧
      vectorLength g (D.velocity θ a) ≤ 41/40 := by
  have h₂' : |h.b (D.curve θ a) θ - 1| + ‖h.db (D.curve θ a) θ‖ ≤ ε := h₂
  have hb : |h.b (D.curve θ a) θ - 1| ≤ ε :=
    (le_add_of_nonneg_right (norm_nonneg (h.db (D.curve θ a) θ))).trans h₂'
  have hW := D.tangential_le θ h₀ (hε.trans (by norm_num)) a h₂ h₃
  have hs : (1/2:ℝ) ≤ √(1 - ε) := Real.le_sqrt_of_sq_le (by linarith)
  have hW' : vectorLength g (D.tangential θ a) ≤ 2 * ε := by
    refine hW.trans ((div_le_iff₀ (by linarith)).mpr ?_)
    nlinarith
  have hN₁ : vectorLength g (h.N (D.curve θ a) θ) = 1 := by rw [vectorLength,h.N_unit,Real.sqrt_one]
  have t₁ := h.N_tangent (D.curve θ a) θ
  have t₂ : mvfderiv I t (D.curve θ a) (h.N (D.curve θ a) θ - Q θ.val) = 0 := by
    rw [map_sub,t₁,hQ₀,sub_zero]
  have t₃ := D.tangential_clock θ a
  have t₄ : mvfderiv I t (D.curve θ a)
      ((h.b (D.curve θ a) θ - 1) • h.N (D.curve θ a) θ) = 0 := by rw [map_smul,t₁,smul_zero]
  have he : D.velocity θ a - Q θ.val = (h.b (D.curve θ a) θ - 1) • h.N (D.curve θ a) θ +
      ((h.N (D.curve θ a) θ - Q θ.val) + D.tangential θ a) := by
    rw [D.velocity_eq]
    module
  have h₄ : vectorLength g (D.velocity θ a - Q θ.val) ≤ 1/40 := by
    rw [he]
    refine (h.length_add t₄ (by rw [map_add,t₂,t₃,add_zero])).trans ?_
    refine (add_le_add_right (h.length_add t₂ t₃) _).trans ?_
    rw [vectorLength_smul,hN₁,mul_one]
    linarith
  refine ⟨h₄,?_⟩
  have h₅ : D.velocity θ a = Q θ.val + (D.velocity θ a - Q θ.val) := (add_sub_cancel _ _).symm
  rw [h₅]
  refine (h.length_add (hQ₀ _) (by rw [map_sub,D.velocity_clock,hQ₀,sub_zero])).trans ?_
  rw [PhaseFamily.isometry_length hQ,norm_eq_of_mem_sphere]
  linarith

variable {K : Set ℝ} {ε δ : ℝ}

/-- The increment of an angular derivative along the terminal path. -/
theorem path_increment (h₀ : 0 ≤ ε) (hε : ε ≤ 1/800) (hδ : δ ≤ 1/50)
    (H₂ : h.D2 (Icc D.start.val D.stop.val) ε) (H₃ : h.D3 (Icc D.start.val D.stop.val) ε)
    (A : Aligned h (Icc D.start.val D.stop.val) δ) (θ₀ : Sphere) {θ : Sphere} {v : planeAt θ}
    (hv : ‖v‖ = 1) (m : ℝ) :
    |h.label θ v (D.curve θ₀ m) - h.label θ v (D.curve θ₀ 0) - m * ⟪v.val,θ₀.val⟫| ≤ |m| / 12 := by
  have hd (a : ℝ) : HasDerivAt (fun r => h.label θ v (D.curve θ₀ r) - r * ⟪v.val,θ₀.val⟫)
      (mvfderiv I (h.label θ v) (D.curve θ₀ a) (D.velocity θ₀ a) - ⟪v.val,θ₀.val⟫) a := by
    have h₁ := (hasDerivAt_id' a).mul_const ⟪v.val,θ₀.val⟫
    rw [one_mul] at h₁
    exact (D.curve_deriv θ₀ (h.smooth_label θ v) a).fun_sub h₁
  have hb (a : ℝ) : ‖mvfderiv I (h.label θ v) (D.curve θ₀ a) (D.velocity θ₀ a) -
      ⟪v.val,θ₀.val⟫‖ ≤ 1/12 := by
    have hp : t (D.curve θ₀ a) ∈ Icc D.start.val D.stop.val := by
      rw [D.curve_clock]
      exact right_mem_Icc.mpr D.lt.le
    obtain ⟨Q,hQ₀,hQ,hN⟩ := A.isometry _ hp
    have h₁ := D.velocity_aligned h₀ hε hδ θ₀ a hQ₀ hQ
      ((le_add_of_nonneg_right (angularLength_nonneg _)).trans (hN θ₀)) (H₂ _ hp θ₀) (H₃ _ hp θ₀)
    have h₂ := h.label_pair hQ₀ hQ hε hδ (hN θ) (H₂ _ hp θ) hv (D.velocity_clock θ₀ a) θ₀.val
    rw [Real.norm_eq_abs]
    linarith [h₁.1,h₁.2]
  have h₁ := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (hd a).hasDerivWithinAt) (fun a _ => hb a) (mem_univ 0) (mem_univ m)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,zero_mul,sub_zero] at h₁
  refine (le_of_eq (congrArg abs ?_)).trans (h₁.trans_eq (by ring))
  ring

variable [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

omit [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
theorem ray_clock (θ : Sphere) {τ : ℝ} (hτ : τ ∈ Icc D.start.val D.stop.val) :
    t (D.ray θ τ) = τ :=
  (congrArg t (D.rays.curve_eq D.first D.x θ ⟨τ,hτ⟩)).trans (D.rays.clock_γ D.first D.x θ ⟨τ,hτ⟩)

omit [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
theorem ray_start (θ : Sphere) : D.ray θ D.start.val = j D.start D.x :=
  (D.rays.curve_eq D.first D.x θ D.first).trans (D.rays.γ_start D.first D.x θ)

omit [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
theorem ray_stop (θ : Sphere) : D.ray θ D.stop.val = D.curve θ 0 := by
  rw [curve,D.path_zero]
  exact D.rays.curve_eq D.first D.x θ D.last

/-- The bounds of the lapse integral under (D1). -/
theorem ℓ_bounds (H₁ : h.D1 (Icc D.start.val D.stop.val)) (θ : Sphere) :
    D.R / 2 ≤ D.ℓ θ ∧ D.ℓ θ ≤ 2 * D.R := by
  have hn (τ : ℝ) (hτ : τ ∈ Icc D.start.val D.stop.val) : h.n (D.ray θ τ) ∈ Icc (1/2:ℝ) 2 :=
    H₁ _ (by rwa [D.ray_clock θ hτ])
  have hi := D.lapse_integrable θ
  constructor
  · have := intervalIntegral.integral_mono_on D.lt.le (intervalIntegrable_const (c := (1/2:ℝ))) hi
      fun τ hτ => (hn τ hτ).1
    rw [intervalIntegral.integral_const,smul_eq_mul] at this
    exact (le_of_eq (by rw [R]; ring)).trans this
  · have := intervalIntegral.integral_mono_on D.lt.le hi (intervalIntegrable_const (c := (2:ℝ)))
      fun τ hτ => (hn τ hτ).2
    rw [intervalIntegral.integral_const,smul_eq_mul] at this
    exact this.trans_eq (by rw [R]; ring)

/-- The increment of an angular derivative along the ray of another direction. -/
theorem ray_increment (hε : ε ≤ 1/800) (hδ : δ ≤ 1/50)
    (H₂ : h.D2 (Icc D.start.val D.stop.val) ε)
    (A : Aligned h (Icc D.start.val D.stop.val) δ) (H₄ : h.D4 (Icc D.start.val D.stop.val) ε)
    (θ₀ : Sphere) {θ : Sphere} {v : planeAt θ} (hv : ‖v‖ = 1) :
    |h.label θ v (D.curve θ₀ 0) - h.label θ v (j D.start D.x) - D.ℓ θ₀ * ⟪v.val,θ₀.val⟫| ≤
      D.ℓ θ₀ * ‖θ.val - θ₀.val‖ / 12 := by
  let F := h.label θ v
  have hF : SmoothScalar I F := h.smooth_label θ v
  let f : ℝ → ℝ := fun τ => F (D.ray θ₀ τ)
  have hu := uniqueDiffOn_Icc D.lt
  have hs : ContDiffOn ℝ ∞ f (Icc D.start.val D.stop.val) :=
    contMDiffOn_iff_contDiffOn.mp ((Coarea.scalar_contMDiff hF).comp_contMDiffOn
      (D.rays.curve_smooth D.first D.x θ₀))
  have hd (τ : ℝ) (hτ : τ ∈ Icc D.start.val D.stop.val) :
      derivWithin f (Icc D.start.val D.stop.val) τ =
        h.n (D.ray θ₀ τ) * mvfderiv I F (D.ray θ₀ τ) (h.L (D.ray θ₀ τ) θ₀) := by
    have h₁ := (hF.mdifferentiable (D.ray θ₀ τ)).hasMFDerivAt.comp_hasMFDerivWithinAt τ
      (D.rays.curve_velocity D.first D.x θ₀ ⟨τ,hτ⟩)
    have h₂ : HasFDerivWithinAt f ((mvfderiv I F (D.ray θ₀ τ)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ
          (h.n (D.ray θ₀ τ) • h.L (D.ray θ₀ τ) θ₀)) : ℝ →L[ℝ] ℝ)
        (Icc D.start.val D.stop.val) τ := hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp h₁
    have h₃ := h₂.hasDerivWithinAt.derivWithin (hu τ hτ)
    rw [h₃,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul,
      map_smul,smul_eq_mul]
  have he := intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc
    (hs.of_le (by simp)) D.lt.le
  have h₁ : f D.stop.val - f D.start.val =
      h.label θ v (D.curve θ₀ 0) - h.label θ v (j D.start D.x) := by
    change F (D.ray θ₀ _) - F (D.ray θ₀ _) = _
    rw [D.ray_stop,D.ray_start]
  have hi := D.lapse_integrable θ₀
  have hc : ContinuousOn (derivWithin f (Icc D.start.val D.stop.val))
      (Icc D.start.val D.stop.val) := hs.continuousOn_derivWithin hu (by simp)
  have hi' : IntervalIntegrable (derivWithin f (Icc D.start.val D.stop.val)) volume
      D.start.val D.stop.val := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le D.lt.le]
  rw [← h₁,← he,ℓ,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub hi' (hi.mul_const _),mul_div_assoc,
    ← intervalIntegral.integral_mul_const,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le D.lt.le ?_ (hi.mul_const _)
  filter_upwards with τ hτ
  have hτ' : τ ∈ Icc D.start.val D.stop.val := Ioc_subset_Icc_self hτ
  have hp : t (D.ray θ₀ τ) ∈ Icc D.start.val D.stop.val := by rwa [D.ray_clock θ₀ hτ']
  obtain ⟨Q,hQ₀,hQ,hN⟩ := A.isometry _ hp
  have hn : 0 < h.n (D.ray θ₀ τ) := h.lapse_pos _
  have h₃ := h.label_normals hQ₀ hQ hε hδ hN (H₂ _ hp θ) (H₄ _ hp θ₀ θ).2 hv
  rw [hd τ hτ',← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos hn,norm_sub_rev θ.val]
  exact mul_le_mul_of_nonneg_left h₃ hn.le

/-- Lemma `st:curved:gradient`. The tolerance of (D1) to (D4) can also be zero. -/
theorem gradient (h₀ : 0 ≤ ε) (hε : ε ≤ 1/800) (hδ : δ ≤ 1/50)
    (H₁ : h.D1 (Icc D.start.val D.stop.val)) (H₂ : h.D2 (Icc D.start.val D.stop.val) ε)
    (H₃ : h.D3 (Icc D.start.val D.stop.val) ε) (H₄ : h.D4 (Icc D.start.val D.stop.val) ε)
    (A : Aligned h (Icc D.start.val D.stop.val) δ) {y : P D.stop} {θ₀ : Sphere}
    (hθ : D.Maximizing y θ₀) :
    D.R / 2 ≤ D.ℓ θ₀ ∧ D.ℓ θ₀ ≤ 2 * D.R ∧ ∀ (θ : Sphere) (v : planeAt θ), ‖v‖ = 1 →
      |angularD (D.G y) θ v - (D.ℓ θ₀ + D.m y) * ⟪v.val,θ₀.val⟫| ≤
        1/12 * (D.ℓ θ₀ * ‖θ.val - θ₀.val‖ + |D.m y|) := by
  refine ⟨(D.ℓ_bounds H₁ θ₀).1,(D.ℓ_bounds H₁ θ₀).2,fun θ v hv => ?_⟩
  have h₁ := D.ray_increment hε hδ H₂ A H₄ θ₀ hv
  have h₂ := D.path_increment h₀ hε hδ H₂ H₃ A θ₀ hv (D.m y)
  have h₃ := (Rays.angular_trace h θ v).2.2 (j D.stop y) (j D.start D.x)
  have h₄ : D.curve θ₀ (D.m y) = j D.stop y := congrArg (j D.stop) (D.path_end θ₀ hθ)
  rw [h₄] at h₂
  have h₅ : angularD (D.G y) θ v = h.label θ v (j D.stop y) - h.label θ v (j D.start D.x) := h₃
  rw [h₅]
  refine (le_of_eq (congrArg abs ?_)).trans (((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq
    (by ring))
  ring

end Curvature.Dispersive.TwoPoint
