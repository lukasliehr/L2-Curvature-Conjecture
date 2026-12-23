import Curvature.Coulomb.Restart.LeafLogarithm
import Curvature.Coulomb.Restart.RotatedFrame

/-!
# The normalized frame of a leaf

Definition `st:x3-043:leaf-logarithm`, second part. The normalized frame is `e = EO` with
`O = exp Φ(g,E)`. It is smooth and orthonormal, its classical rotational connection is
`A = O⁻¹ΓO + O⁻¹dO`, and `A` satisfies `div_g A = 0` weakly and `tr_g ∇A = 0` at every point.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field)
open Sobolev (axis classicalGradient)
open Connection.Buffer (H)

local notation "I" => 𝓘(ℝ, X)

theorem gaugeRotation_smooth {φ : SkewX} (h : ContDiff ℝ ∞ φ.representative) :
    ContDiff ℝ ∞ (gaugeRotation φ) :=
  (Elliptic.Gauge.exp_smooth (A := Mat₃)).comp (Skew₃.subtypeL.contDiff.comp h)

theorem gaugeRotation_orthogonal (φ : SkewX) (x : X) :
    (gaugeRotation φ x).transpose * gaugeRotation φ x = 1 :=
  (mem_rotation₃.mp (gaugeRotation_mem φ x)).1

/-- The weak differential of a smooth function is the classical one. -/
theorem weak_classical {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {g : BilinearField I X} (hg : IsRiemannian I g) {f : X → W} (hf : ContDiff ℝ ∞ f)
    {G : X → Form W} (h : WeakCov g (function f) (fieldOne G)) :
    ∀ᵐ x, ∀ j, G x j = fderiv ℝ f x (axis j) := by
  have h₁ := (smooth_function.mpr hf.contMDiff).weak hg.toSmoothMetric
  rw [differential_eq hg.toSmoothMetric hf.contMDiff, differential_fieldOne] at h₁
  have h₂ := (ae_density hg).mp (h.unique hg h₁)
  filter_upwards [h₂] with x hx j
  have h₃ := congrArg (fun U : MultilinearMap ℝ (fun _ : Fin 1 => X) W =>
    U (tupleAxis fun _ => j)) hx
  exact ((fieldOne_axis G x fun _ => j).symm.trans h₃).trans
    (fieldOne_axis (classicalGradient f) x fun _ => j)

theorem components_axis (F : Field X Mat₃ 1) (x : X) (j : Fin 3) :
    components F x j = F x (tupleAxis fun _ => j) := entry_refl F (fun _ => j) x

/-- A smooth one-form which represents a class with vanishing weak divergence. -/
theorem divergence_of_class {g : BilinearField I X} (hg : IsRiemannian I g) {F : Field X Mat₃ 1}
    (hF : Smooth F) (hs : ∀ x v, F x v ∈ Skew₃) {A : L2Field (Form Skew₃)}
    (hA : ∀ᵐ x, ∀ j, (A x j : Mat₃) = F x (tupleAxis fun _ => j))
    (h : ∀ w : Tests X Skew₃, divergence hg (fieldOne A) w = 0) :
    ∀ w : Tests X Mat₃, divergence hg F w = 0 := by
  refine (skew_divergence_iff hg hF hs).mp fun w => ?_
  have h₁ : skewComponents F =ᵐ[volume] A := by
    filter_upwards [hA] with x hx
    refine PiLp.ext fun j => Subtype.ext (Eq.trans ?_ (hx j).symm)
    rw [skewComponents_apply, components_axis]
    exact congrArg Subtype.val (Skew₃.orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨F x (tupleAxis fun _ => j), hs x _⟩)
  have h₂ := fieldOne_congr h₁
  rw [fieldOne_skewComponents] at h₂
  exact (divergence_congr hg h₂ w).trans (h w)

namespace WindowData

variable {a b C_S K C_A t : ℝ} (D : WindowData a b C_S K C_A)

/-- The rotation `O(t) = exp Φ(g(t),E(t))`. -/
def leafRotation (t : ℝ) : X → Mat₃ := gaugeRotation (D.leafLogarithm t)

/-- The normalized frame `e(t) = E(t)O(t)`. -/
def normalizedFrame (t : ℝ) : Fin 3 → X → X := rotatedFrame (D.frame t) (D.leafRotation t)

/-- The classical external rotational connection of the normalized frame. -/
def normalizedConnection (ht : t ∈ Icc a b) : Field X Mat₃ 1 :=
  rotational (D.riemannian ht).toSmoothMetric (D.normalizedFrame t)

variable (ht : t ∈ Icc a b) (h : D.connectionNorm ht ≤ gaugeThreshold C_S K)
include ht h

theorem leafRotation_smooth : ContDiff ℝ ∞ (D.leafRotation t) :=
  gaugeRotation_smooth (D.leafLogarithm_regular ht h).1

theorem normalizedFrame_frame : Frame (D.metric t) (D.normalizedFrame t) :=
  (D.isFrame ht).rotated (D.leafRotation_smooth ht h) (gaugeRotation_orthogonal _)

theorem normalizedConnection_apply (x : X) (v : Fin 1 → X) :
    D.normalizedConnection ht x v =
      (D.leafRotation t x)⁻¹ * D.connection t x v * D.leafRotation t x +
        (D.leafRotation t x)⁻¹ * fderiv ℝ (D.leafRotation t) x (v 0) := by
  rw [D.connection_eq ht]
  exact rotational_rotated (D.riemannian ht) (D.isFrame ht) (D.leafRotation_smooth ht h)
    (gaugeRotation_orthogonal _) x v

theorem normalizedConnection_divergence (w : Tests X Mat₃) :
    divergence (D.riemannian ht) (D.normalizedConnection ht) w = 0 := by
  have hl := (D.leafLogarithm_spec ht h).1
  have hf := D.normalizedFrame_frame ht h
  obtain ⟨A, dO, h₁, h₂, h₃, -⟩ :=
    ((D.coulomb_gauge ht h le_rfl).2.2.1 (D.leafLogarithm t) hl.1 hl.2).connection
  have h₄ := weak_classical (D.riemannian ht) (D.leafRotation_smooth ht h) h₁
  refine divergence_of_class (D.riemannian ht) (rotational_smooth (D.riemannian ht) hf)
    (rotational_skew (D.riemannian ht) hf) (A := A.value) ?_ h₃ w
  filter_upwards [h₂, h₄, D.connectionClass_ae ht] with x h₅ h₆ h₇ j
  refine (h₅ j).trans (Eq.trans ?_ (D.normalizedConnection_apply ht h x _).symm)
  rw [h₇ j, components_axis, h₆ j]
  rfl

theorem normalizedConnection_trace (x : X) :
    traceForm (D.riemannian ht) (cov (D.riemannian ht).toSmoothMetric
      (D.normalizedConnection ht)) x = 0 :=
  (divergence_trace_iff (D.riemannian ht) (rotational_smooth (D.riemannian ht)
    (D.normalizedFrame_frame ht h))).mp (D.normalizedConnection_divergence ht h) x

/-- Definition `st:x3-043:leaf-logarithm`. On a leaf of a normal window, in particular of a
singleton window, with `‖Γ‖ ≤ η₁(C_S,K)` the logarithm `Φ` is the unique fixed point of
`v ↦ -R_g(Γ + B_Γ(v))` in the closed ball of radius `r₁(C_S,K)`. Its representative is smooth and
its gradient lies in every `Hᵐ`. The frame `e = EO`, `O = exp Φ`, is smooth and orthonormal with the
classical connection `A = O⁻¹ΓO + O⁻¹dO`, for which `div_g A = 0` weakly and `tr_g ∇A = 0`
pointwise. -/
theorem leaf_logarithm :
    (((D.leaf ht).normX Skew₃).size (D.leafLogarithm t) ≤ gaugeRadius C_S K ∧
      D.leafLogarithm t = -((D.regularLeaf ht).inverse Skew₃ (D.connectionClass t +
        skewRemainder (D.connectionClass t) (D.leafLogarithm t)))) ∧
    (∀ ψ : SkewX, ((D.leaf ht).normX Skew₃).size ψ ≤ gaugeRadius C_S K →
      ψ = -((D.regularLeaf ht).inverse Skew₃
        (D.connectionClass t + skewRemainder (D.connectionClass t) ψ)) → ψ = D.leafLogarithm t) ∧
    (ContDiff ℝ ∞ (D.leafLogarithm t).representative ∧
      (D.leafLogarithm t).representative =ᵐ[volume] (D.leafLogarithm t).value ∧
      ∀ m, ∃ G : H m (Form Skew₃),
        H.value m G =ᵐ[volume] classicalGradient (D.leafLogarithm t).representative) ∧
    (∀ x, D.leafRotation t x = NormedSpace.exp ((D.leafLogarithm t).representative x : Mat₃) ∧
      D.leafRotation t x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      ∀ j, D.normalizedFrame t j x = ∑ i, D.leafRotation t x i j • D.frame t i x) ∧
    Frame (D.metric t) (D.normalizedFrame t) ∧
    (∀ x (v : Fin 1 → X), D.normalizedConnection ht x v =
      (D.leafRotation t x)⁻¹ * D.connection t x v * D.leafRotation t x +
        (D.leafRotation t x)⁻¹ * fderiv ℝ (D.leafRotation t) x (v 0)) ∧
    (∀ w : Tests X Mat₃, divergence (D.riemannian ht) (D.normalizedConnection ht) w = 0) ∧
    ∀ x, traceForm (D.riemannian ht) (cov (D.riemannian ht).toSmoothMetric
      (D.normalizedConnection ht)) x = 0 :=
  ⟨(D.leafLogarithm_spec ht h).1, fun ψ h₁ h₂ => (D.leafLogarithm_spec ht h).2 ψ ⟨h₁, h₂⟩,
    ⟨(D.leafLogarithm_regular ht h).1, (D.leafLogarithm t).representative_ae,
      (D.leafLogarithm_regular ht h).2⟩,
    fun x => ⟨rfl, gaugeRotation_mem _ x, fun _ => rfl⟩, D.normalizedFrame_frame ht h,
    D.normalizedConnection_apply ht h, D.normalizedConnection_divergence ht h,
    D.normalizedConnection_trace ht h⟩

end WindowData
end Curvature.Coulomb
