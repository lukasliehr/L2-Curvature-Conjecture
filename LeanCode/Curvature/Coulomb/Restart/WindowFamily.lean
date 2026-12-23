import Curvature.Coulomb.Restart.NormalizedFrame

/-!
# A smooth normalized family on a normal window

Theorem `st:coulomb-restart:smooth-family:window`. On a normal window with `‖Γ(t)‖ ≤ γ ≤ γ₀(C_S,K)`
on every leaf the logarithms `φ(t) = Φ(g(t),E(t))` form a smooth path in `X` with gradients in
`C^∞(I;Hᵐ)`. The logarithm and the normalized frame `e = E exp φ` are jointly smooth up to the
endpoints, `e` has the orientation of the initial frame and its classical connection is divergence
free on every leaf. If `Γ(t₀)` is divergence free, then `φ(t₀) = 0`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (Form)
open Sobolev (axis classicalGradient)
open Connection (Buffer.Path)
open CoordinateDensity (matrix)
open Window (SobolevPath)

local notation "I" => 𝓘(ℝ, X)

/-- Smoothness of a family is smoothness on the closed slab, also for a singleton. -/
theorem familySmooth_iff_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a b : ℝ} (hab : a ≤ b) {f : ℝ × X → F} :
    FamilySmooth a b f ↔ ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ) := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [familySmooth_singleton]
    constructor
    · intro h
      refine (h.comp contDiff_snd).contDiffOn.congr fun z hz => ?_
      exact congrArg f (Prod.ext (le_antisymm hz.1.2 hz.1.1) rfl)
    · intro h
      exact contDiffOn_univ.mp (h.comp (f := fun x : X => (a, x))
        (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ => ⟨⟨le_rfl, le_rfl⟩, mem_univ _⟩)
  · rw [familySmooth_iff hab, slab_smooth_iff hab]

/-- A continuous function without zeros has the same sign at both ends. -/
theorem sign_endpoints {f : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t) (hf : ContinuousOn f (Icc a t))
    (h₀ : ∀ s ∈ Icc a t, f s ≠ 0) : SignType.sign (f t) = SignType.sign (f a) := by
  rcases (h₀ a ⟨le_rfl, hat⟩).lt_or_gt with h₁ | h₁ <;>
    rcases (h₀ t ⟨hat, le_rfl⟩).lt_or_gt with h₂ | h₂
  · rw [sign_neg h₁, sign_neg h₂]
  · obtain ⟨s, hs, h⟩ := intermediate_value_Icc hat hf ⟨h₁.le, h₂.le⟩
    exact absurd h (h₀ s hs)
  · obtain ⟨s, hs, h⟩ := intermediate_value_Icc' hat hf ⟨h₂.le, h₁.le⟩
    exact absurd h (h₀ s hs)
  · rw [sign_pos h₁, sign_pos h₂]

theorem Frame.det_ne {g : BilinearField I X} {E : Fin 3 → X → X} (h : Frame g E) (x : X) :
    (frameArray fun j => E j x).det ≠ 0 := by
  intro h₀
  have h₁ := congrArg Matrix.det (h.gram_one x)
  rw [Matrix.det_mul, h₀, mul_zero, Matrix.det_one] at h₁
  exact zero_ne_one h₁

namespace WindowData

variable {a b C_S K C_A : ℝ} (D : WindowData a b C_S K C_A)

theorem frame_contDiffOn (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => D.frame z.1 j z.2) (Icc a b ×ˢ univ) :=
  (familySmooth_iff_contDiffOn D.le).mp (D.smooth_E j)

/-- The orientation of the frame is constant in time. -/
theorem frame_sign {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    SignType.sign (frameArray fun j => D.frame t j x).det =
      SignType.sign (frameArray fun j => D.frame a j x).det := by
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  refine sign_endpoints (f := fun s => (frameArray fun j => D.frame s j x).det) ht.1 ?_
    fun s hs' => (D.isFrame (hs hs')).det_ne x
  refine (Continuous.matrix_det continuous_id).comp_continuousOn ?_
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  refine (EuclideanSpace.proj i : X →L[ℝ] ℝ).continuous.comp_continuousOn ?_
  exact (D.frame_contDiffOn j).continuousOn.comp (f := fun s : ℝ => (s, x))
    (continuous_id.prodMk continuous_const).continuousOn fun s hs' => ⟨hs hs', mem_univ _⟩

variable (h : ∀ t (ht : t ∈ Icc a b), D.connectionNorm ht ≤ gaugeThreshold C_S K)
include h

theorem logarithm_contDiffOn : ContDiffOn ℝ ∞
    (fun z : ℝ × X => (D.leafLogarithm z.1).representative z.2) (Icc a b ×ˢ univ) := by
  have h₁ := (D.isFixedFamily_logarithm h).orbit
  refine ((Shift.pointX (V := Skew₃) 0).contDiff.comp_contDiffOn h₁).congr fun z _ => ?_
  exact ((Shift.pointX_shift 0 z.2 (D.leafLogarithm z.1)).trans
    (congrArg _ (zero_add z.2))).symm

theorem rotation_contDiffOn : ContDiffOn ℝ ∞
    (fun z : ℝ × X => D.leafRotation z.1 z.2) (Icc a b ×ˢ univ) :=
  (Elliptic.Gauge.exp_smooth (A := Mat₃)).comp_contDiffOn
    (Skew₃.subtypeL.contDiff.comp_contDiffOn (D.logarithm_contDiffOn h))

theorem normalizedFrame_contDiffOn (j : Fin 3) : ContDiffOn ℝ ∞
    (fun z : ℝ × X => D.normalizedFrame z.1 j z.2) (Icc a b ×ˢ univ) := by
  have h₁ (i : Fin 3) : ContDiffOn ℝ ∞ (fun z : ℝ × X => D.leafRotation z.1 z.2 i j)
      (Icc a b ×ˢ univ) :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).contDiff.comp_contDiffOn
      (D.rotation_contDiffOn h)
  exact ContDiffOn.sum (s := Finset.univ)
    (f := fun i (z : ℝ × X) => D.leafRotation z.1 z.2 i j • (D.frame z.1 i z.2 : X))
      fun i _ => (h₁ i).smul (D.frame_contDiffOn i)

omit h in
theorem normalizedFrame_sign {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    SignType.sign (frameArray fun j => D.normalizedFrame t j x).det =
      SignType.sign (frameArray fun j => D.frame a j x).det := by
  have h₁ : (frameArray fun j => D.normalizedFrame t j x).det =
      (frameArray fun j => D.frame t j x).det := by
    refine (congrArg Matrix.det (frameArray_rotated (D.frame t) (D.leafRotation t) x)).trans ?_
    rw [Matrix.det_mul, show (D.leafRotation t x).det = 1 from
      (mem_rotation₃.mp (gaugeRotation_mem _ x)).2, mul_one]
  rw [h₁]
  exact D.frame_sign ht x

omit h in
/-- The logarithm vanishes on a leaf with a divergence free connection. -/
theorem leafLogarithm_zero {t : ℝ} (ht : t ∈ Icc a b)
    (hη : D.connectionNorm ht ≤ gaugeThreshold C_S K)
    (hd : ∀ w : Tests X Mat₃, divergence (D.riemannian ht) (D.connection t) w = 0) :
    D.leafLogarithm t = 0 := by
  have hl := (D.leafLogarithm_spec ht hη).1
  refine ((D.coulomb_gauge ht hη le_rfl).2.2.1 (D.leafLogarithm t) hl.1 hl.2).zero fun w => ?_
  have h₁ := (skew_divergence_iff (D.riemannian ht) (D.connection_smooth ht)
    (D.connection_mem ht)).mpr hd w
  exact (divergence_congr (D.riemannian ht) (D.connectionClass_field ht) w).symm.trans h₁

end WindowData

/-- Theorem `st:coulomb-restart:smooth-family:window`. -/
theorem WindowData.smooth_family {a b C_S K C_A γ : ℝ} (D : WindowData a b C_S K C_A)
    (hγ : γ ≤ windowThreshold C_S K) (h : ∀ t (ht : t ∈ Icc a b), D.connectionNorm ht ≤ γ) :
    Buffer.Path a b ⊤ D.leafLogarithm ∧
    (∀ m, SobolevPath a b ⊤ m fun t => classicalGradient (D.leafLogarithm t).representative) ∧
    FamilySmooth a b (fun z => (D.leafLogarithm z.1).representative z.2) ∧
    (∀ j, FamilySmooth a b fun z => D.normalizedFrame z.1 j z.2) ∧
    (∀ t ∈ Icc a b, ∀ x, SignType.sign (frameArray fun j => D.normalizedFrame t j x).det =
      SignType.sign (frameArray fun j => D.frame a j x).det) ∧
    (∀ t (ht : t ∈ Icc a b), Frame (D.metric t) (D.normalizedFrame t) ∧
      (∀ x (v : Fin 1 → X), D.normalizedConnection ht x v =
        (D.leafRotation t x)⁻¹ * D.connection t x v * D.leafRotation t x +
          (D.leafRotation t x)⁻¹ * fderiv ℝ (D.leafRotation t) x (v 0)) ∧
      (∀ w : Tests X Mat₃, divergence (D.riemannian ht) (D.normalizedConnection ht) w = 0) ∧
      ∀ x, traceForm (D.riemannian ht) (cov (D.riemannian ht).toSmoothMetric
        (D.normalizedConnection ht)) x = 0) ∧
    ∀ t₀ (h₀ : t₀ ∈ Icc a b),
      (∀ w : Tests X Mat₃, divergence (D.riemannian h₀) (D.connection t₀) w = 0) →
        D.leafLogarithm t₀ = 0 := by
  have hη (t : ℝ) (ht : t ∈ Icc a b) : D.connectionNorm ht ≤ gaugeThreshold C_S K :=
    (h t ht).trans (hγ.trans windowThreshold_le)
  have h₁ := window_implicit (D.isFixedFamily_logarithm hη)
  exact ⟨h₁.1, h₁.2.2.2, (familySmooth_iff_contDiffOn D.le).mpr (D.logarithm_contDiffOn hη),
    fun j => (familySmooth_iff_contDiffOn D.le).mpr (D.normalizedFrame_contDiffOn hη j),
    fun t ht x => D.normalizedFrame_sign ht x,
    fun t ht => ⟨D.normalizedFrame_frame ht (hη t ht), D.normalizedConnection_apply ht (hη t ht),
      D.normalizedConnection_divergence ht (hη t ht), D.normalizedConnection_trace ht (hη t ht)⟩,
    fun t₀ h₀ hd => D.leafLogarithm_zero h₀ (hη t₀ h₀) hd⟩

end Curvature.Coulomb
