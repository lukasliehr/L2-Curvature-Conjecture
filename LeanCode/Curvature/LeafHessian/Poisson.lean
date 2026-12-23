import Curvature.LeafInverse.Smooth

/-!
# The compact Green identity and the pointwise Poisson equation

`st:fm171-1:compact-green` and `st:fm171-2:pointwise-poisson`. The divergence theorem holds on any
Riemannian three-manifold without boundary, since a finite smooth partition reduces it to one
chart. Compact smooth tests separate continuous functions, because the volume is positive on open
sets. No global chart is used.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LeafHessian
open Green (pair)
open Harmonic (X laplacian volumeMeasure)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {u f φ : M → ℝ}

/-- **Lemma `st:fm171-1:compact-green`**, the divergence theorem for compact smooth tests. -/
theorem compact_green {Y : ∀ x : M, TangentSpace I x} (hY : ContMDiff I (I).tangent ∞ (T% Y))
    (hφ : ContMDiff I ℝ₀ ∞ φ) (hk : HasCompactSupport φ) :
    Integrable (fun x => φ x * hg.divergence Y x) (volumeMeasure hg) ∧
    Integrable (fun x => mvfderiv I φ x (Y x)) (volumeMeasure hg) ∧
    ∫ x, φ x * hg.divergence Y x ∂volumeMeasure hg =
      -∫ x, mvfderiv I φ x (Y x) ∂volumeMeasure hg :=
  hg.toSmoothMetric.global_parts b₃ (hY.of_le (by simp)) (hφ.of_le (by simp))
    (hk.inter_right isClosed_closure)

/-- **Lemma `st:fm171-1:compact-green`**, the pairing of the distribution `-Δ_g u`. -/
theorem laplacian_pairing (hu : ContMDiff I ℝ₀ ∞ u) (hφ : ContMDiff I ℝ₀ ∞ φ)
    (hk : HasCompactSupport φ) :
    Integrable (fun x => -laplacian hg u x * φ x) (volumeMeasure hg) ∧
    Integrable (pair g (mvfderiv I u) (mvfderiv I φ)) (volumeMeasure hg) ∧
    ∫ x, -laplacian hg u x * φ x ∂volumeMeasure hg =
      ∫ x, pair g (mvfderiv I u) (mvfderiv I φ) x ∂volumeMeasure hg := by
  have h₂ : ContMDiffOn I ℝ₀ 2 u univ :=
    hu.contMDiffOn.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hφ' := (Green.test_univ φ).mpr ⟨hφ,hk⟩
  obtain ⟨h₁,h₃,h₄⟩ := Green.laplacian_parts hg isOpen_univ h₂ (ψ := φ)
    ⟨hφ'.1.of_le (by simp),hφ'.2⟩
  simp only [integrableOn_univ,setIntegral_univ] at h₁ h₃ h₄
  have he : (fun x => -laplacian hg u x * φ x) = fun x => -(φ x * laplacian hg u x) := by
    funext x
    ring
  exact ⟨he ▸ h₁.neg,h₃,by rw [he,integral_neg,h₄,neg_neg]⟩

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
theorem laplacian_continuous (hu : ContMDiff I ℝ₀ ∞ u) : Continuous (laplacian hg u) :=
  hg.divergence_continuous (ReferenceLapse.gradient_field hg hu)

/-- The weak and the pointwise Poisson equations agree for a continuous source. -/
theorem poisson_iff (hu : ContMDiff I ℝ₀ ∞ u) (hf : Continuous f) :
    (∀ φ : M → ℝ, ContMDiff I ℝ₀ ∞ φ → HasCompactSupport φ →
      ∫ x, pair g (mvfderiv I u) (mvfderiv I φ) x ∂volumeMeasure hg =
        ∫ x, f x * φ x ∂volumeMeasure hg) ↔ ∀ x, -laplacian hg u x = f x := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties b₃).1
  constructor
  · intro h x
    refine sub_eq_zero.mp (LeafInverse.zero_of_tests hg (k := fun x => -laplacian hg u x - f x)
      ((laplacian_continuous hg hu).neg.sub hf) (fun φ hφ => ?_) x)
    obtain ⟨hs,hk⟩ := (Green.test_univ φ).mp hφ
    obtain ⟨h₁,-,h₂⟩ := laplacian_pairing hg hu hs hk
    have h₃ : Integrable (fun x => f x * φ x) (volumeMeasure hg) :=
      (hf.mul hs.continuous).integrable_of_hasCompactSupport hk.mul_left
    have he : (fun x => φ x * (-laplacian hg u x - f x)) =
        fun x => -laplacian hg u x * φ x - f x * φ x := by
      funext x
      ring
    rw [he,integral_sub h₁ h₃,h₂,h φ hs hk,sub_self]
  · intro h φ hφ hk
    rw [← (laplacian_pairing hg hu hφ hk).2.2]
    exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [h x])

/-- **Lemma `st:fm171-2:pointwise-poisson`.** A smooth weak solution of the Poisson equation with a
smooth source is a pointwise solution. -/
theorem pointwise_poisson (hu : ContMDiff I ℝ₀ ∞ u) (hf : ContMDiff I ℝ₀ ∞ f)
    (h : ∀ φ : M → ℝ, ContMDiff I ℝ₀ ∞ φ → HasCompactSupport φ →
      ∫ x, pair g (mvfderiv I u) (mvfderiv I φ) x ∂volumeMeasure hg =
        ∫ x, f x * φ x ∂volumeMeasure hg) (x : M) : -laplacian hg u x = f x :=
  (poisson_iff hg hu hf.continuous).mp h x

end Curvature.LeafHessian
