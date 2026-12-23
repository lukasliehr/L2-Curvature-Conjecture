import Curvature.Dispersive.TwoPoint.Basic

/-!
# The path in the terminal optical coordinates

Lemma `st:dispersive:normal-path-lemma`. Moving only the first optical coordinate on the later
slice gives a smooth path from the endpoint of the ray to the given point. Its velocity is the
normal times `b` up to a small vector tangent to the screen.
-/

open Set Module Manifold MeasureTheory
open scoped Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Dispersive

open Angular (Sphere Space planeAt)
open Coarea (vectorLength)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {u : M × Sphere → ℝ}

namespace PhaseFamily

variable (h : PhaseFamily (V := V) I g J t P j o u) {p : M} {θ : Sphere}

include h in
/-- The length of a vector tangent to the slice. -/
theorem length_sq {X : TangentSpace I p} (hX : mvfderiv I t p X = 0) :
    vectorLength g X ^ 2 = g p X X := by
  refine Real.sq_sqrt ?_
  rcases eq_or_ne X 0 with rfl | hn
  · rw [map_zero]
  · exact (h.spatial_positive hX hn).le

/-- If the angular differential of the normal is injective, it maps onto the vectors tangent to the
slice and orthogonal to the normal. -/
theorem dN_onto (hinj : Function.Injective (h.dN p θ)) {W : TangentSpace I p}
    (hW : mvfderiv I t p W = 0) (hN : g p (h.N p θ) W = 0) : ∃ v, h.dN p θ v = W := by
  letI := tangent_finite I p
  let L : TangentSpace I p →ₗ[ℝ] ℝ × ℝ :=
    (mvfderiv I t p).toLinearMap.prod (g p (h.N p θ)).toLinearMap
  have hL : Function.Surjective L := by
    rintro ⟨r,s⟩
    obtain ⟨Y,hY⟩ := h.dt_surjective p r
    refine ⟨Y + (s - g p (h.N p θ) Y) • h.N p θ,Prod.ext ?_ ?_⟩
    · change mvfderiv I t p (Y + (s - g p (h.N p θ) Y) • h.N p θ) = r
      rw [map_add,map_smul,h.N_tangent,smul_zero,add_zero,hY]
    · change g p (h.N p θ) (Y + (s - g p (h.N p θ) Y) • h.N p θ) = s
      rw [map_add,map_smul,h.N_unit,smul_eq_mul,mul_one,add_sub_cancel]
  have hk : finrank ℝ (LinearMap.ker L) = 2 := by
    have H := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hL,finrank_top,finrank_prod,finrank_self,tangent_finrank,
      h.dimension] at H
    omega
  let A : planeAt θ →ₗ[ℝ] LinearMap.ker L := (h.dN p θ).toLinearMap.codRestrict _ fun v =>
    Prod.ext (h.dN_tangent p v) (h.N_dN p v)
  have hA : Function.Injective A := fun v w hvw => hinj (congrArg Subtype.val hvw)
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((Angular.planeAt_finrank θ).trans hk.symm)).mp hA ⟨W,Prod.ext hW hN⟩
  exact ⟨v,congrArg Subtype.val hv⟩

/-- By (D3) the angular differential of the normal is bounded below. -/
theorem dN_lower {ε : ℝ} (h₃ : h.D3At ε p θ) (v : planeAt θ) :
    (1 - ε) * ‖v‖ ^ 2 ≤ vectorLength g (h.dN p θ v) ^ 2 := by
  rw [h.length_sq (h.dN_tangent p v)]
  have := (abs_le.mp (h₃ v v)).1
  rw [Gram,real_inner_self_eq_norm_sq] at this
  nlinarith

end PhaseFamily

namespace TwoPoint

variable {h : PhaseFamily (V := V) I g J t P j o u} (D : TwoPoint h) (θ : Sphere)

/-- The path in the later slice on which only the first optical coordinate moves. -/
def path (a : ℝ) : P D.stop :=
  (D.rays.optical D.last θ).symm (h.Φ D.start θ D.x + WithLp.toLp 2 (a,0))

/-- The path as an ambient curve. -/
def curve (a : ℝ) : M := j D.stop (D.path θ a)

theorem Φ_path (a : ℝ) :
    h.Φ D.stop θ (D.path θ a) = h.Φ D.start θ D.x + WithLp.toLp 2 (a,0) := by
  have := (D.rays.optical D.last θ).apply_symm_apply (h.Φ D.start θ D.x + WithLp.toLp 2 (a,0))
  rwa [D.rays.optical_eq] at this

theorem path_smooth : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,V) ∞ (D.path θ) := by
  refine (D.rays.optical D.last θ).symm.contMDiff.comp (ContDiff.contMDiff ?_)
  exact contDiff_const.add ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (planeAt θ)).symm.contDiff.comp
    (contDiff_id.prodMk contDiff_const))

/-- The path starts at the endpoint of the ray. -/
theorem path_zero : D.path θ 0 = D.z θ := by
  refine D.rays.ζ_unique D.first D.x θ D.last ?_
  refine (D.Φ_path θ 0).trans ?_
  rw [show ((0:ℝ),(0:planeAt θ)) = 0 from rfl,WithLp.toLp_zero,add_zero]
  rfl

theorem curve_smooth : ContMDiff 𝓘(ℝ,ℝ) I ∞ (D.curve θ) :=
  (h.smooth D.stop).comp (D.path_smooth θ)

theorem curve_clock (a : ℝ) : t (D.curve θ a) = D.stop.val := h.level D.stop _

theorem curve_phase (a : ℝ) : u (D.curve θ a,θ) = u (j D.start D.x,θ) + a :=
  congrArg (fun y : Target θ => y.fst) (D.Φ_path θ a)

theorem curve_angular (a : ℝ) : angularD (fun ν => u (D.curve θ a,ν)) θ =
    angularD (fun ν => u (j D.start D.x,ν)) θ := by
  refine (InnerProductSpace.toDual ℝ (planeAt θ)).symm.injective ?_
  refine (congrArg (fun y : Target θ => y.snd) (D.Φ_path θ a)).trans ?_
  exact add_zero _

/-- At a maximizing direction the path ends at the given point. -/
theorem path_end {y : P D.stop} (hθ : D.Maximizing y θ) : D.path θ (D.m y) = y := by
  refine D.rays.Φ_injective θ D.last ((D.Φ_path θ (D.m y)).trans ?_)
  have h₁ : u (j D.stop y,θ) = u (j D.start D.x,θ) + D.m y := by
    rw [← hθ,G]
    ring
  have h₂ : angularD (fun ν => u (j D.start D.x,ν)) θ = angularD (fun ν => u (j D.stop y,ν)) θ := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h₃ := (Rays.angular_trace h θ v).2.2 (j D.stop y) (j D.start D.x)
    have h₄ : angularD (D.G y) θ v = 0 := DFunLike.congr_fun
      (critical hθ.le ((D.G_smooth y).mdifferentiable (by simp) θ)).2 v
    exact (sub_eq_zero.mp (h₃.symm.trans h₄)).symm
  have h₃ : angularGradient (fun ν => u (j D.start D.x,ν)) θ + 0 =
      angularGradient (fun ν => u (j D.stop y,ν)) θ := by
    rw [add_zero,angularGradient,angularGradient,h₂]
  exact congrArg (WithLp.toLp 2) (Prod.ext h₁.symm h₃)

/-- The velocity of the ambient path. -/
def velocity (a : ℝ) : TangentSpace I (D.curve θ a) :=
  mfderiv 𝓘(ℝ,ℝ) I (D.curve θ) a (1:ℝ)

/-- The chain rule for a smooth function along the path. -/
theorem curve_deriv {f : M → ℝ} (hf : SmoothScalar I f) (a : ℝ) :
    HasDerivAt (fun r => f (D.curve θ r)) (mvfderiv I f (D.curve θ a) (D.velocity θ a)) a := by
  have h₁ := (hf.mdifferentiable (D.curve θ a)).hasMFDerivAt.comp a
    ((D.curve_smooth θ).mdifferentiable (by simp) a).hasMFDerivAt
  have h₂ : HasFDerivAt (fun r => f (D.curve θ r))
      ((mvfderiv I f (D.curve θ a)).comp (mfderiv 𝓘(ℝ,ℝ) I (D.curve θ) a) : ℝ →L[ℝ] ℝ) a :=
    hasMFDerivAt_iff_hasFDerivAt.mp h₁
  have h₃ := h₂.hasDerivAt
  exact h₃

theorem velocity_clock (a : ℝ) : mvfderiv I t (D.curve θ a) (D.velocity θ a) = 0 := by
  have h₁ := D.curve_deriv θ h.smooth_clock a
  rw [show (fun r => t (D.curve θ r)) = fun _ => D.stop.val from funext (D.curve_clock θ)] at h₁
  exact h₁.unique (hasDerivAt_const _ _)

theorem velocity_phase (a : ℝ) :
    mvfderiv I (fun q => u (q,θ)) (D.curve θ a) (D.velocity θ a) = 1 := by
  have h₁ := D.curve_deriv θ (h.smooth_at θ) a
  rw [show (fun r => u (D.curve θ r,θ)) = fun r => u (j D.start D.x,θ) + r from
    funext (D.curve_phase θ)] at h₁
  exact h₁.unique ((hasDerivAt_id' a).const_add _)

theorem velocity_label (a : ℝ) (v : planeAt θ) :
    mvfderiv I (h.label θ v) (D.curve θ a) (D.velocity θ a) = 0 := by
  have h₁ := D.curve_deriv θ (h.smooth_label θ v) a
  rw [show (fun r => h.label θ v (D.curve θ r)) = fun _ => h.label θ v (j D.start D.x) from
    funext fun r => DFunLike.congr_fun (D.curve_angular θ r) v] at h₁
  exact h₁.unique (hasDerivAt_const _ _)

/-- The part of the velocity tangent to the screen. -/
def tangential (a : ℝ) : TangentSpace I (D.curve θ a) :=
  D.velocity θ a - h.b (D.curve θ a) θ • h.N (D.curve θ a) θ

theorem velocity_eq (a : ℝ) : D.velocity θ a =
    h.b (D.curve θ a) θ • h.N (D.curve θ a) θ + D.tangential θ a := (add_sub_cancel _ _).symm

theorem velocity_normal (a : ℝ) :
    g (D.curve θ a) (h.N (D.curve θ a) θ) (D.velocity θ a) = h.b (D.curve θ a) θ := by
  have h₁ := Curvature.Dispersive.sliceGradient_pair h.toTemporalSlab (fun q => u (q,θ))
    (D.velocity_clock θ a)
  have h₂ : g (D.curve θ a) (h.grad (D.curve θ a) θ) (D.velocity θ a) = 1 :=
    h₁.trans (D.velocity_phase θ a)
  rw [h.grad_eq,map_smul,smul_apply,smul_eq_mul,inv_mul_eq_iff_eq_mul₀ (h.b_pos _ θ).ne',
    mul_one] at h₂
  exact h₂

theorem tangential_clock (a : ℝ) : mvfderiv I t (D.curve θ a) (D.tangential θ a) = 0 := by
  rw [tangential,map_sub,map_smul,h.N_tangent,smul_zero,sub_zero,velocity_clock]

theorem tangential_normal (a : ℝ) :
    g (D.curve θ a) (h.N (D.curve θ a) θ) (D.tangential θ a) = 0 := by
  rw [tangential,map_sub,map_smul,h.N_unit,velocity_normal,smul_eq_mul,mul_one,sub_self]

/-- The tangential part is dual to the angular differential of b. -/
theorem tangential_dN (a : ℝ) (v : planeAt θ) :
    g (D.curve θ a) (h.dN (D.curve θ a) θ v) (D.tangential θ a) = h.db (D.curve θ a) θ v := by
  have h₁ := (Curvature.Dispersive.sliceGradient_pair h.toTemporalSlab (h.label θ v)
    (D.velocity_clock θ a)).trans (D.velocity_label θ a v)
  have hb := (h.b_pos (D.curve θ a) θ).ne'
  have h₂ : g (D.curve θ a) (h.dN (D.curve θ a) θ v) (h.N (D.curve θ a) θ) = 0 :=
    (h.metric.symm _ _ _).trans (h.N_dN _ v)
  rw [h.grad_label,map_add,add_apply,map_smul,smul_apply,map_smul,smul_apply,velocity_normal,
    smul_eq_mul,smul_eq_mul] at h₁
  rw [tangential,map_sub,map_smul,h₂,smul_zero,sub_zero]
  field_simp at h₁
  linarith

/-- The bound of the tangential part by (D2) and (D3) at the point. -/
theorem tangential_le {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε ≤ 1/20) (a : ℝ)
    (h₂ : h.D2At ε (D.curve θ a) θ) (h₃ : h.D3At ε (D.curve θ a) θ) :
    vectorLength g (D.tangential θ a) ≤ ε / √(1 - ε) := by
  have h₁ : 0 < 1 - ε := by linarith
  have hinj : Function.Injective (h.dN (D.curve θ a) θ) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have := h.dN_lower h₃ v
    rw [hv,vectorLength,map_zero,Real.sqrt_zero,zero_pow two_ne_zero] at this
    have h₄ : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h₄ (sq_nonneg _)))
  obtain ⟨v,hv⟩ := h.dN_onto hinj (D.tangential_clock θ a) (D.tangential_normal θ a)
  have h₄ := D.tangential_dN θ a v
  have h₅ := h.dN_lower h₃ v
  rw [hv] at h₄ h₅
  rw [← h.length_sq (D.tangential_clock θ a)] at h₄
  set w := vectorLength g (D.tangential θ a)
  have hw : 0 ≤ w := vectorLength_nonneg _
  have hs := Real.sqrt_pos.mpr h₁
  have h₆ : √(1 - ε) * ‖v‖ ≤ w := by
    refine abs_le_of_sq_le_sq' ?_ hw |>.2
    rw [mul_pow,Real.sq_sqrt h₁.le]
    exact h₅
  have h₇ : h.db (D.curve θ a) θ v ≤ ε * ‖v‖ := by
    refine (le_abs_self _).trans (((h.db (D.curve θ a) θ).le_opNorm v).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans h₂
  rw [le_div_iff₀ hs]
  rcases hw.eq_or_lt with h₈ | h₈
  · rw [← h₈,zero_mul]
    exact h₀
  refine le_of_mul_le_mul_left ?_ h₈
  calc w * (w * √(1 - ε)) = √(1 - ε) * w ^ 2 := by ring
    _ ≤ √(1 - ε) * (ε * ‖v‖) := mul_le_mul_of_nonneg_left (h₄.trans_le h₇) hs.le
    _ = ε * (√(1 - ε) * ‖v‖) := by ring
    _ ≤ ε * w := mul_le_mul_of_nonneg_left h₆ h₀
    _ = w * ε := mul_comm _ _

/-- Lemma `st:dispersive:normal-path-lemma`. -/
theorem normal_path {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε ≤ 1/20) (h₂ : h.D2 {D.stop.val} ε)
    (h₃ : h.D3 {D.stop.val} ε) {y : P D.stop} (hθ : D.Maximizing y θ) :
    (∀ a, D.path θ a = (D.rays.optical D.last θ).symm
      (WithLp.toLp 2 (u (j D.start D.x,θ) + a,
        angularGradient (fun ν => u (j D.start D.x,ν)) θ))) ∧
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,V) ∞ (D.path θ) ∧ D.path θ 0 = D.z θ ∧ D.path θ (D.m y) = y ∧
    ∀ a, let p := j D.stop (D.path θ a)
      ∃ W : TangentSpace I p, mvfderiv I t p W = 0 ∧
        mfderiv 𝓘(ℝ,ℝ) I (fun r => j D.stop (D.path θ r)) a (1:ℝ) = h.b p θ • h.N p θ + W ∧
        g p W (h.N p θ) = 0 ∧ vectorLength g W ≤ ε / √(1 - ε) := by
  refine ⟨fun a => ?_,D.path_smooth θ,D.path_zero θ,D.path_end θ hθ,fun a => ?_⟩
  · refine congrArg (D.rays.optical D.last θ).symm (congrArg (WithLp.toLp 2) (Prod.ext rfl ?_))
    exact add_zero _
  · have hp : t (D.curve θ a) ∈ ({D.stop.val} : Set ℝ) := D.curve_clock θ a
    exact ⟨D.tangential θ a,D.tangential_clock θ a,D.velocity_eq θ a,
      (h.metric.symm _ _ _).trans (D.tangential_normal θ a),
      D.tangential_le θ h₀ hε a (h₂ _ hp θ) (h₃ _ hp θ)⟩

end TwoPoint

end Curvature.Dispersive
