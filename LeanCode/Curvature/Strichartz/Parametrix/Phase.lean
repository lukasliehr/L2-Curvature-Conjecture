import Curvature.Atoms.Setting.Family
import Curvature.Atoms.Sheet.Measure
import Curvature.Dispersive.Phase.Null
import Curvature.Measure.Coarea.Signed
import Curvature.Strichartz.Parametrix.Joint

/-!
# Signed phases of a parametrix

Definition `st:strichartz:setting` (3). A phase of sign `σ` is jointly smooth in the point and the
angle, solves the eikonal equation and has `σ T u < 0`. At a fixed angle it is a signed phase in the
sense of the null setting, so its levels are embedded null faces with boundary in the caps. The
function `σ u` is a phase family of the dispersive setting.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strichartz

open Angular (Sphere)
open Coarea (slope sliceGradient)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]

/-- A phase of sign `σ`. Spacetime and slice derivatives fix the angle. -/
structure Phase (I : ModelWithCorners ℝ E H) [ChartedSpace H M] (g : BilinearField I M)
    (t : M → ℝ) (σ : ℝ) (u : M × Sphere → ℝ) : Prop where
  smooth : SmoothScalar (I.prod (𝓡 2)) u
  sign : σ = -1 ∨ σ = 1
  null : ∀ p θ, g p (gradient I g (fun q => u (q,θ)) p) (gradient I g (fun q => u (q,θ)) p) = 0
  positive : ∀ p θ, 0 < slope I g t (fun q => u (q,θ)) p
  signed : ∀ p θ, σ * mvfderiv I (fun q => u (q,θ)) p (normal I g t p) < 0

namespace Phase

variable {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {g : BilinearField I M} {t : M → ℝ}
    {σ : ℝ} {u : M × Sphere → ℝ} (U : Phase I g t σ u)

/-- The null lapse `b = |∇u|⁻¹`. -/
def b (_U : Phase I g t σ u) (p : M) (θ : Sphere) : ℝ := (slope I g t (fun q => u (q,θ)) p)⁻¹

/-- The unit normal `N = b ∇u` of the sections. -/
def N (p : M) (θ : Sphere) : TangentSpace I p :=
  U.b p θ • sliceGradient I g t (fun q => u (q,θ)) p

/-- The future null generator `ℓ = T + σ N`. -/
def ell (p : M) (θ : Sphere) : TangentSpace I p := normal I g t p + σ • U.N p θ

omit [FiniteDimensional ℝ E] in
theorem b_pos (p : M) (θ : Sphere) : 0 < U.b p θ := inv_pos.mpr (U.positive p θ)

omit [FiniteDimensional ℝ E] in
theorem slope_eq (p : M) (θ : Sphere) : slope I g t (fun q => u (q,θ)) p = (U.b p θ)⁻¹ :=
  (inv_inv _).symm

omit [FiniteDimensional ℝ E] in
include U in
theorem sign_sq : σ * σ = 1 := by rcases U.sign with h | h <;> rw [h] <;> norm_num

omit [FiniteDimensional ℝ E] in
include U in
theorem sign_abs : |σ| = 1 := by rcases U.sign with h | h <;> rw [h] <;> norm_num

omit [FiniteDimensional ℝ E] in
/-- The unit normal has unit length. -/
theorem N_unit (p : M) (θ : Sphere) : g p (U.N p θ) (U.N p θ) = 1 := by
  have hv : slope I g t (fun q => u (q,θ)) p ^ 2 = g p (sliceGradient I g t (fun q => u (q,θ)) p)
      (sliceGradient I g t (fun q => u (q,θ)) p) :=
    Real.sq_sqrt (Real.sqrt_pos.mp (U.positive p θ)).le
  rw [N,map_smul (g p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← hv,b]
  have := (U.positive p θ).ne'
  field_simp

variable [IsManifold I ∞ M] {J : Time.Domain} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g}

section Temporal

variable (h : Coarea.TemporalSlab (V := V) I g J t P j)

include U h

/-- The slice gradient has length `|Tu|`. -/
theorem slope_sq (p : M) (θ : Sphere) : slope I g t (fun q => u (q,θ)) p ^ 2 =
    mvfderiv I (fun q => u (q,θ)) p (normal I g t p) ^ 2 := by
  have he := U.null p θ
  rw [Dispersive.gradient_split (t := t) (fun q => u (q,θ)) p] at he
  have hs' : g p (normal I g t p) (sliceGradient I g t (fun q => u (q,θ)) p) = 0 :=
    Dispersive.sliceGradient_perp h _ p
  have hs : g p (sliceGradient I g t (fun q => u (q,θ)) p) (normal I g t p) = 0 :=
    (h.metric.symm p _ _).trans hs'
  have ht : g p (normal I g t p) (normal I g t p) = -1 := h.unit p
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hs,hs',ht] at he
  have hv : g p (sliceGradient I g t (fun q => u (q,θ)) p)
      (sliceGradient I g t (fun q => u (q,θ)) p) =
        mvfderiv I (fun q => u (q,θ)) p (normal I g t p) ^ 2 := by linear_combination he
  rw [Coarea.slope,Real.sq_sqrt (hv ▸ sq_nonneg _),hv]

/-- The signed equation `Tu = -σ|∇u|`. -/
theorem equation (p : M) (θ : Sphere) : mvfderiv I (fun q => u (q,θ)) p (normal I g t p) =
    -σ * slope I g t (fun q => u (q,θ)) p := by
  have h₁ := U.slope_sq h p θ
  have h₂ := U.signed p θ
  have h₃ := U.positive p θ
  have h₄ : slope I g t (fun q => u (q,θ)) p =
      -(σ * mvfderiv I (fun q => u (q,θ)) p (normal I g t p)) := by
    refine (sq_eq_sq₀ h₃.le (by linarith)).mp ?_
    rw [h₁]
    linear_combination -mvfderiv I (fun q => u (q,θ)) p (normal I g t p) ^ 2 * U.sign_sq
  rw [h₄]
  linear_combination -mvfderiv I (fun q => u (q,θ)) p (normal I g t p) * U.sign_sq

/-- At a fixed angle the phase is a signed phase of the null setting. -/
theorem fixed (ht : SmoothScalar I t) (θ : Sphere) :
    Coarea.SignedPhase (V := V) I g J t P j σ (fun q => u (q,θ)) where
  toTemporalSlab := h
  smooth_t := ht
  smooth_u := U.smooth.fixed θ
  sign := U.sign
  slope_pos p := U.positive p θ
  signed p := U.equation h p θ

omit U in
/-- The equation `Tu = -σ|∇u|` with positive slope characterizes the phases of sign `σ`. -/
theorem of_equation (hu : SmoothScalar (I.prod (𝓡 2)) u) (hσ : σ = -1 ∨ σ = 1)
    (hp : ∀ p θ, 0 < slope I g t (fun q => u (q,θ)) p)
    (he : ∀ p θ, mvfderiv I (fun q => u (q,θ)) p (normal I g t p) =
      -σ * slope I g t (fun q => u (q,θ)) p) : Phase I g t σ u := by
  have hs : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  refine ⟨hu,hσ,fun p θ => ?_,hp,fun p θ => ?_⟩
  · rw [Dispersive.gradient_split (t := t) (fun q => u (q,θ)) p,he]
    have hs' : g p (normal I g t p) (sliceGradient I g t (fun q => u (q,θ)) p) = 0 :=
      Dispersive.sliceGradient_perp h _ p
    have hs₁ : g p (sliceGradient I g t (fun q => u (q,θ)) p) (normal I g t p) = 0 :=
      (h.metric.symm p _ _).trans hs'
    have ht : g p (normal I g t p) (normal I g t p) = -1 := h.unit p
    have hv : slope I g t (fun q => u (q,θ)) p ^ 2 = g p (sliceGradient I g t (fun q => u (q,θ)) p)
        (sliceGradient I g t (fun q => u (q,θ)) p) :=
      Real.sq_sqrt (Real.sqrt_pos.mp (hp p θ)).le
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hs₁,hs',ht]
    rw [← hv]
    linear_combination -slope I g t (fun q => u (q,θ)) p ^ 2 * hs
  · rw [he]
    have := hp p θ
    nlinarith

/-- The unit normal is tangent to the slice. -/
theorem N_tangent (p : M) (θ : Sphere) : mvfderiv I t p (U.N p θ) = 0 := by
  rw [N,map_smul,Dispersive.sliceGradient_tangent h,smul_zero]

/-- The derivative of the phase in spatial directions is `b⁻¹ g(N,·)`. -/
theorem deriv_spatial {p : M} {θ : Sphere} {v : TangentSpace I p} (hv : mvfderiv I t p v = 0) :
    mvfderiv I (fun q => u (q,θ)) p v = (U.b p θ)⁻¹ * g p (U.N p θ) v := by
  rw [← Dispersive.sliceGradient_pair h _ hv,N,map_smul (g p),smul_apply,smul_eq_mul,
    inv_mul_cancel_left₀ (U.b_pos p θ).ne']

theorem deriv_time (p : M) (θ : Sphere) :
    mvfderiv I (fun q => u (q,θ)) p (normal I g t p) = -σ * (U.b p θ)⁻¹ := by
  rw [U.equation h,U.slope_eq]

/-- The raised differential is `σ b⁻¹ ℓ`. -/
theorem gradient_eq (p : M) (θ : Sphere) :
    gradient I g (fun q => u (q,θ)) p = (σ * (U.b p θ)⁻¹) • U.ell p θ := by
  have hn : sliceGradient I g t (fun q => u (q,θ)) p = (U.b p θ)⁻¹ • U.N p θ := by
    rw [N,inv_smul_smul₀ (U.b_pos p θ).ne']
  rw [Dispersive.gradient_split (t := t) (fun q => u (q,θ)) p,U.deriv_time h,hn,ell,smul_add,
    smul_smul]
  congr 1
  · congr 1
    ring
  · congr 1
    linear_combination -(U.b p θ)⁻¹ * U.sign_sq

/-- The generator is future null with unit time component. -/
theorem ell_null (p : M) (θ : Sphere) :
    g p (U.ell p θ) (U.ell p θ) = 0 ∧ g p (U.ell p θ) (normal I g t p) = -1 := by
  have hs' : g p (normal I g t p) (U.N p θ) = 0 :=
    (Dispersive.time_perp_iff h p _).mpr (U.N_tangent h p θ)
  have hs : g p (U.N p θ) (normal I g t p) = 0 := (h.metric.symm p _ _).trans hs'
  have ht : g p (normal I g t p) (normal I g t p) = -1 := h.unit p
  simp only [ell,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hs,hs',ht,U.N_unit]
  constructor
  · linear_combination U.sign_sq
  · ring

/-- The kernel of the differential is the orthogonal complement of the generator. -/
theorem kernel_iff (p : M) (θ : Sphere) (v : TangentSpace I p) :
    mvfderiv I (fun q => u (q,θ)) p v = 0 ↔ g p (U.ell p θ) v = 0 := by
  rw [← h.metric.toSmoothMetric.gradient_pairing,U.gradient_eq h,map_smul (g p),smul_apply,
    smul_eq_mul]
  have h₁ : σ ≠ 0 := by rcases U.sign with h | h <;> rw [h] <;> norm_num
  have h₂ := (U.b_pos p θ).ne'
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero h₁ (inv_ne_zero h₂))
  · intro h
    rw [h,mul_zero]

/-- The normal, null lapse and generator of the null setting at a fixed angle. -/
theorem fixed_fields (ht : SmoothScalar I t) (θ : Sphere) (p : M) :
    (U.fixed h ht θ).null.b p = U.b p θ ∧ (U.fixed h ht θ).null.N p = σ • U.N p θ ∧
      (U.fixed h ht θ).null.L p = U.ell p θ := by
  have h₁ : (U.fixed h ht θ).null.N p = σ • U.N p θ := by
    rw [(U.fixed h ht θ).null_N,N,b,smul_smul,div_eq_mul_inv]
  exact ⟨(U.fixed h ht θ).null_b p,h₁,congrArg (normal I g t p + ·) h₁⟩

end Temporal

section Dispersive

variable (h : Dispersive.TimeSlab (V := V) I g J t P j o)

include U h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] U h in
theorem scale_deriv {f : M → ℝ} (hf : SmoothScalar I f) [IsManifold I 1 M] (p : M) :
    mvfderiv I (fun q => σ * f q) p = σ • mvfderiv I f p :=
  Coarea.mvfderiv_scale σ (hf.mdifferentiable p)

/-- The function `σ u` is a phase family of the dispersive setting. -/
theorem family : Dispersive.PhaseFamily (V := V) I g J t P j o (fun w => σ * u w) where
  toTimeSlab := h
  smooth_u := (SmoothScalar.constant σ).mul U.smooth
  null p θ := by
    have he : gradient I g (fun q => σ * u (q,θ)) p = σ • gradient I g (fun q => u (q,θ)) p := by
      rw [gradient,Coarea.mvfderiv_scale σ ((U.smooth.fixed θ).mdifferentiable p),map_smul]
      rfl
    change g p (gradient I g (fun q => σ * u (q,θ)) p) (gradient I g (fun q => σ * u (q,θ)) p) = 0
    rw [he,map_smul (g p),smul_apply,map_smul,U.null,smul_zero,smul_zero]
  negative p θ := by
    rw [Coarea.mvfderiv_scale σ ((U.smooth.fixed θ).mdifferentiable p)]
    exact U.signed p θ

/-- The null lapse of the family is the one of the phase, its normal is `σ N` and its generator
is `ℓ`. -/
theorem family_fields (p : M) (θ : Sphere) : (U.family h).b p θ = U.b p θ ∧
    (U.family h).N p θ = σ • U.N p θ ∧ (U.family h).L p θ = U.ell p θ := by
  have hb : (U.family h).b p θ = U.b p θ := by
    have he : (U.family h).Tu p θ = -(U.b p θ)⁻¹ := by
      change mvfderiv I (fun q => σ * u (q,θ)) p (normal I g t p) = _
      rw [Coarea.mvfderiv_scale σ ((U.smooth.fixed θ).mdifferentiable p),smul_apply,
        U.deriv_time h.toTemporalSlab,smul_eq_mul]
      linear_combination -(U.b p θ)⁻¹ * U.sign_sq
    rw [Dispersive.PhaseFamily.b,he,inv_neg,inv_inv,neg_neg]
  have hN : (U.family h).N p θ = σ • U.N p θ := by
    have he : (U.family h).grad p θ = σ • sliceGradient I g t (fun q => u (q,θ)) p :=
      Coarea.sliceGradient_scale σ ((U.smooth.fixed θ).mdifferentiable p)
    rw [Dispersive.PhaseFamily.N,hb,he,N,smul_comm]
  exact ⟨hb,hN,congrArg (normal I g t p + ·) hN⟩

end Dispersive

end Phase
end Curvature.Strichartz
