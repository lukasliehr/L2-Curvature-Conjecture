import Curvature.Optical.SignedPhase.Basic

/-!
# Change of the sign of a phase

For `st:fd149-2:faces` and `st:fd149-2:chart`. The product of a phase of sign `σ` with a sign `s`
is a phase of sign `sσ`. It has the same null lapse and the same generator, the normal is
multiplied by `s`, and fixed signed phase data are preserved with the same comparison number.
-/

open Set Module Manifold IsManifold
open scoped Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature

open Angular (Sphere planeAt)
open Dispersive (angularD angularGradient Target)

theorem Dispersive.angularD_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Sphere → F} {θ : Sphere} (c : ℝ) (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ,F) f θ) :
    angularD (fun ν => c • f ν) θ = c • angularD f θ := by
  ext v
  have h := angularD_comp (A := (c • ContinuousLinearMap.id ℝ F : F →L[ℝ] F))
    (ContinuousLinearMap.differentiableAt _) hf v
  rw [ContinuousLinearMap.fderiv] at h
  exact h

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace V N]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {t : M → ℝ} {σ : ℝ} {u : M × Sphere → ℝ} {s : ℝ}

namespace Strichartz.Phase

omit [FiniteDimensional ℝ E] in
theorem angle_differentiable (U : Phase I g t σ u) (p : M) (θ : Sphere) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) (fun ν => u (p,ν)) θ := by
  obtain ⟨G,D,R⟩ := Dispersive.exists_rep U.smooth (mem_extChartAt_source (I := I) p) θ
  exact R.angle_smooth.mdifferentiableAt (by simp)

section

variable [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem point_differentiable (U : Phase I g t σ u) (p : M) (θ : Sphere) :
    MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => u (q,θ)) p := (U.smooth.fixed θ).mdifferentiable p

omit [FiniteDimensional ℝ E] in
/-- The phase `s u` for a sign `s`. -/
theorem smul (U : Phase I g t σ u) (hs : s = -1 ∨ s = 1) :
    Phase I g t (s*σ) (fun w => s * u w) where
  smooth := (SmoothScalar.constant s).mul U.smooth
  sign := by
    rcases hs with h | h <;> rcases U.sign with h' | h' <;> rw [h,h'] <;> norm_num
  null p θ := by
    have hg : gradient I g (fun q => s * u (q,θ)) p = s • gradient I g (fun q => u (q,θ)) p := by
      rw [gradient,Coarea.mvfderiv_scale s (U.point_differentiable p θ),map_smul]
      rfl
    rw [hg,map_smul (g p),smul_apply,map_smul,U.null p θ,smul_zero,smul_zero]
  positive p θ := by
    rw [Coarea.slope_scale s (U.point_differentiable p θ)]
    have : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    rw [this,one_mul]
    exact U.positive p θ
  signed p θ := by
    rw [Coarea.mvfderiv_scale s (U.point_differentiable p θ),smul_apply,smul_eq_mul]
    have : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    have h := U.signed p θ
    calc s * σ * (s * mvfderiv I (fun q => u (q,θ)) p (normal I g t p)) =
          (s * s) * (σ * mvfderiv I (fun q => u (q,θ)) p (normal I g t p)) := by ring
      _ < 0 := by rw [this,one_mul]; exact h

omit [FiniteDimensional ℝ E] in
theorem smul_b (U : Phase I g t σ u) (hs : s = -1 ∨ s = 1) (p : M) :
    (U.smul hs).b p = U.b p := by
  funext θ
  rw [b,b,Coarea.slope_scale s (U.point_differentiable p θ)]
  rcases hs with h | h <;> rw [h] <;> norm_num

omit [FiniteDimensional ℝ E] in
theorem smul_N (U : Phase I g t σ u) (hs : s = -1 ∨ s = 1) (p : M) (θ : Sphere) :
    (U.smul hs).N p θ = s • U.N p θ := by
  rw [N,U.smul_b hs,Coarea.sliceGradient_scale s (U.point_differentiable p θ),N,smul_comm]

omit [FiniteDimensional ℝ E] in
theorem smul_ell (U : Phase I g t σ u) (hs : s = -1 ∨ s = 1) (p : M) (θ : Sphere) :
    (U.smul hs).ell p θ = U.ell p θ := by
  have : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  rw [ell,ell,U.smul_N hs,smul_smul,show s * σ * s = s * s * σ by ring,this,one_mul]

end

end Strichartz.Phase

namespace Optical

section Map

variable {J : Time.Domain} {P : J → Type*} (j : ∀ r, P r → M)

omit [TopologicalSpace M] in
/-- The optical map of `s u` is the multiple of the optical map of u. -/
theorem opticalMap_smul (s : ℝ) (r : J) (θ : Sphere) {z : P r}
    (hu : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) (fun ν => u (j r z,ν)) θ) :
    opticalMap j (fun w => s * u w) r θ z = s • opticalMap j u r θ z := by
  have ha : angularGradient (fun ν => s * u (j r z,ν)) θ =
      s • angularGradient (fun ν => u (j r z,ν)) θ := by
    rw [angularGradient,angularGradient,← map_smul]
    exact congrArg _ (Dispersive.angularD_smul s hu)
  exact congrArg (fun v => (WithLp.toLp 2 (s * u (j r z,θ),v) : Target θ)) ha

end Map

variable [IsManifold I ∞ M] {J : Time.Domain}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {F : ℝ × N → M} {t₀ t₁ K : ℝ}

/-- Fixed signed phase data are preserved by a change of sign. -/
theorem FixedPhase.smul (h : FixedPhase (V := V) I g J t P j o F σ u t₀ t₁ K)
    (hs : s = -1 ∨ s = 1) :
    FixedPhase (V := V) I g J t P j o F (s*σ) (fun w => s * u w) t₀ t₁ K where
  slab := h.slab
  lt := h.lt
  short := h.short
  interval := h.interval
  lapse_mem := h.lapse_mem
  product := h.product
  phase := h.phase.smul hs
  charts r θ := by
    obtain ⟨e,he⟩ := h.charts r θ
    have h₀ : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
    refine ⟨e.trans (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Target θ)
      (Units.mk0 s h₀)).toDiffeomorph,funext fun z => ?_⟩
    rw [opticalMap_smul j s r θ (h.phase.angle_differentiable _ θ),← he]
    rfl
  one_le := h.one_le
  null_lapse p θ := by
    rw [h.phase.smul_b hs]
    exact h.null_lapse p θ
  angular p θ := by
    rw [h.phase.smul_b hs]
    exact h.angular p θ
  gram p θ ζ := by
    let G : E →L[ℝ] E →L[ℝ] ℝ := g p
    let x : E := angularD (F := E) (h.phase.N p) θ ζ
    let n : Sphere → E := h.phase.N p
    have hN : ((h.phase.smul hs).N p : Sphere → E) = fun ν => s • n ν :=
      funext fun ν => h.phase.smul_N hs p ν
    have hx : angularD (F := E) ((h.phase.smul hs).N p) θ ζ = s • x := by
      refine (congrArg (fun f : Sphere → E => angularD f θ ζ) hN).trans ?_
      exact DFunLike.congr_fun (Dispersive.angularD_smul (f := n) s
        ((h.N_angle p θ).mdifferentiableAt (by simp))) ζ
    have hq : G (s • x) (s • x) = G x x := by
      have : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
      simp only [map_smul,smul_apply,smul_eq_mul]
      rw [← mul_assoc,this,one_mul]
    have hg := h.gram p θ ζ
    change K⁻¹ * ‖ζ‖^2 ≤ G (angularD (F := E) ((h.phase.smul hs).N p) θ ζ)
      (angularD (F := E) ((h.phase.smul hs).N p) θ ζ) ∧
        G (angularD (F := E) ((h.phase.smul hs).N p) θ ζ)
          (angularD (F := E) ((h.phase.smul hs).N p) θ ζ) ≤ K * ‖ζ‖^2
    rw [hx,hq]
    exact hg

end Optical
end Curvature
