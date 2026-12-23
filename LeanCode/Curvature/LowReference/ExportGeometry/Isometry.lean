import Curvature.Geometry.Bochner.Norm
import Curvature.Geometry.IsometricPullbacks
import Curvature.LowReference.SignedInput.Intrinsic
import Curvature.ReferenceLapse.Low.Hessian

/-!
# Norms on a leaf and in its labels

For `st:fd180-6:geometry`. A diffeomorphism from the labels onto a leaf which pulls the leaf metric
back to a given metric preserves the norms of the second form and of its covariant derivative, the
length of a differential, the Hessian of a function and the Ricci tensor. The factor `±1` of the
second form does not change its norms.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.ExportGeometry

open Bochner (dfTensor df_apply)
open Elliptic.ReferenceLapse (tensorNorm_smul)
open Green.LogLapse (P R)
open Harmonic (X volumeMeasure)
open IsometricPullback (pull)
open ReferenceLapse (tensorH1)
open SignedInput (covJets_smul ofFormField_smul)

local notation "S₃" => 𝓘(ℝ,X)

section Differential

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S₃ ∞ M]
    {g : BilinearField S₃ M} (hg : IsRiemannian S₃ g) {f : M → ℝ}
    (hf : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ f)
include hf

/-- The first covariant derivative of a function has the length of the differential. -/
theorem df_length (p : M) :
    hg.tensorNorm (dfTensor Initial.basis hg.toSmoothMetric f p) = hg.differentialNorm f p := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) p
  refine (sq_eq_sq₀ (a := hg.tensorNorm (dfTensor Initial.basis hg.toSmoothMetric f p))
    (Real.sqrt_nonneg _) (hg.differentialNorm_nonneg f p)).mp ?_
  rw [Bochner.df_norm hg hf,DivCurl.differentialNorm_sq hg f e,
    show g p (gradient S₃ g f p) (gradient S₃ g f p) =
      (g p).toBilinForm (gradient S₃ g f p) (gradient S₃ g f p) from rfl,e.property.squared]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  rw [← e.property.coord]
  exact hg.toSmoothMetric.gradient_pairing f p (e.val i)

/-- The tensor of a differential has the length of the differential. -/
theorem covector_length (p : M) :
    hg.tensorNorm ((Tensor.oneFormEquiv _).symm (mvfderiv S₃ f p).toLinearMap) =
      hg.differentialNorm f p := by
  refine Eq.trans (congrArg hg.tensorNorm ?_) (df_length hg hf p)
  exact ((LinearEquiv.eq_symm_apply _).mpr
    (LinearMap.ext (df_apply hg.toSmoothMetric hf Initial.basis))).symm

end Differential

/-- A constant multiple of a smooth tensor field is smooth. -/
theorem regular_factor {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold S₃ ∞ M] {q : ℕ} {F : Tensor.Field X M 0 q}
    (hF : Tensor.RegularOn Initial.basis ∞ F univ) (s : ℝ) :
    Tensor.RegularOn Initial.basis ∞ (s • F) univ := by
  intro χ hχ I J
  refine ((contDiffOn_const (c := s)).mul (hF χ hχ I J)).congr fun z _ => ?_
  simp only [Tensor.inChart,Pi.smul_apply,map_smul,smul_eq_mul]

/-- A scalar factor passes through the covariant derivative. -/
theorem derivative_factor {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold S₃ ∞ M] {g : BilinearField S₃ M} (hg : IsRiemannian S₃ g) {q : ℕ}
    {F : Tensor.Field X M 0 q} (hF : Tensor.RegularOn Initial.basis ∞ F univ) (s : ℝ)
    (hs : Tensor.RegularOn Initial.basis ∞ (s • F) univ) :
    Tensor.covariantDerivative Initial.basis hg.toSmoothMetric (s • F) =
      s • Tensor.covariantDerivative Initial.basis hg.toSmoothMetric F := by
  have h := covJets_smul hg hF.coarea hs.coarea rfl 1
  rwa [hg.covJets_succ,hg.covJets_succ] at h

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace X M]
    [ChartedSpace X N] [IsManifold S₃ ∞ M] [IsManifold S₃ ∞ N] (e : M ≃ₘ^∞⟮S₃,S₃⟯ N)
    {g k : BilinearField S₃ M} {h k' : BilinearField S₃ N} (hg : IsRiemannian S₃ g)
    (hh : IsRiemannian S₃ h) (he : inducedField S₃ S₃ e h = g)

theorem pull_scalar (f : N → ℝ) : pull e (Tensor.scalar X f) = Tensor.scalar X (f ∘ e) := by
  funext x
  letI := tangent_finite S₃ x
  letI := tangent_finite S₃ (e x)
  refine (Tensor.scalarEquiv _).injective ?_
  rw [Tensor.scalarEquiv_apply _ Fin.elim0 Fin.elim0,IsometricPullback.evaluate,
    ← Tensor.scalarEquiv_apply]
  exact (LinearEquiv.apply_symm_apply _ _).trans (LinearEquiv.apply_symm_apply _ _).symm

include hg hh he

/-- The Hessian in the labels is the pullback of the Hessian. -/
theorem pull_hessian {f : N → ℝ} (hf : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ f) :
    pull e (Tensor.hessian Initial.basis hh.toSmoothMetric f) =
      Tensor.hessian Initial.basis hg.toSmoothMetric (f ∘ e) := by
  have h₀ := Tensor.smooth_scalar Initial.basis isOpen_univ hf.contMDiffOn
  have h₁ := Tensor.smooth_covariantDerivative hh.toSmoothMetric isOpen_univ h₀
  rw [Tensor.hessian,Tensor.hessian,← IsometricPullback.covariantDerivative e hg hh he
    Initial.basis h₁,← IsometricPullback.covariantDerivative e hg hh he Initial.basis h₀,
    pull_scalar]

/-- The length of a differential. -/
theorem differential_image {f : N → ℝ} (hf : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ f) (x : M) :
    hh.differentialNorm f (e x) = hg.differentialNorm (f ∘ e) x := by
  have h₀ := Tensor.smooth_scalar Initial.basis isOpen_univ hf.contMDiffOn
  rw [← df_length hh hf,← df_length hg (hf.comp e.contMDiff),
    ← IsometricPullback.tensorNorm e hg hh he,dfTensor,dfTensor,
    ← IsometricPullback.covariantDerivative e hg hh he Initial.basis h₀,pull_scalar]

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace N]
    [BorelSpace N] [SecondCountableTopology N]

/-- The norm of a tensor on the leaf in the labels. -/
theorem norm_image {r s : ℕ} (A : Tensor.Field X N r s) (q : ℝ≥0∞) :
    eLpNorm (fun y => hh.tensorNorm (A y)) q (volumeMeasure hh) =
      eLpNorm (fun x => hg.tensorNorm (pull e A x)) q (volumeMeasure hg) := by
  have h := IsometricPullback.tensor_eLpNorm e hg hh he (EuclideanSpace.basisFun (Fin 3) ℝ) univ A q
  rw [image_univ,(show Function.Surjective e from e.surjective).range_eq,Measure.restrict_univ,
    Measure.restrict_univ] at h
  exact h.symm

/-- The map preserves the metric volumes. -/
theorem measure_image : MeasurePreserving e (volumeMeasure hg) (volumeMeasure hh) :=
  IsometricPullback.measure_preserving e hg hh he (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- A norm of a scalar function. -/
theorem scalar_image (f : N → ℝ) (q : ℝ≥0∞) :
    eLpNorm f q (volumeMeasure hh) = eLpNorm (fun x => f (e x)) q (volumeMeasure hg) := by
  rw [← (measure_image e hg hh he).map_eq]
  exact e.toHomeomorph.measurableEmbedding.eLpNorm_map_measure

/-- The norm of the Hessian of a function. -/
theorem hessian_image {f : N → ℝ} (hf : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ f) (q : ℝ≥0∞) :
    eLpNorm (fun y => hh.tensorNorm (Tensor.hessian Initial.basis hh.toSmoothMetric f y)) q
        (volumeMeasure hh) = eLpNorm (P hg (f ∘ e)) q (volumeMeasure hg) := by
  rw [norm_image e hg hh he,pull_hessian e hg hh he hf]
  rfl

/-- The norm of the Ricci tensor. -/
theorem ricci_image (q : ℝ≥0∞) :
    eLpNorm (fun y => hh.tensorNorm (hh.ricciJetTensor 0 y)) q (volumeMeasure hh) =
      eLpNorm (R hg) q (volumeMeasure hg) := by
  rw [norm_image e hg hh he,← IsometricPullback.ricciJetTensor e hg hh he 0]
  rfl

/-- The `H¹` norm of a second form which pulls back to `± k`. -/
theorem second_image {s : ℝ} (hs : |s| = 1) (hk : inducedField S₃ S₃ e k' = s • k)
    (h₀ : Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField k') univ) :
    tensorH1 hh (Tensor.ofFormField k') = tensorH1 hg (Tensor.ofFormField k) := by
  have hp : pull e (Tensor.ofFormField k') = s • Tensor.ofFormField k :=
    (IsometricPullback.form e hk).symm.trans (ofFormField_smul s k)
  have h₂ : Tensor.RegularOn Initial.basis ∞ (s • Tensor.ofFormField k) univ :=
    hp ▸ IsometricPullback.pull_regular e Initial.basis h₀
  have h₁ : Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField k) univ := by
    have h := regular_factor h₂ s
    rwa [smul_smul,← abs_mul_abs_self,hs,one_mul,one_smul] at h
  have hd : pull e (Tensor.covariantDerivative Initial.basis hh.toSmoothMetric
      (Tensor.ofFormField k')) = s • Tensor.covariantDerivative Initial.basis hg.toSmoothMetric
        (Tensor.ofFormField k) := by
    rw [← IsometricPullback.covariantDerivative e hg hh he Initial.basis h₀,hp,
      derivative_factor hg h₁ s h₂]
  have hn {r l : ℕ} (A : Tensor.Field X N r l) (A' : Tensor.Field X M r l)
      (h : pull e A = s • A') : eLpNorm (fun y => hh.tensorNorm (A y)) 2 (volumeMeasure hh) =
        eLpNorm (fun x => hg.tensorNorm (A' x)) 2 (volumeMeasure hg) := by
    rw [norm_image e hg hh he,h]
    refine congrArg (fun f => eLpNorm f 2 (volumeMeasure hg)) (funext fun x => ?_)
    rw [Pi.smul_apply,tensorNorm_smul hg,hs,one_mul]
  exact congrArg₂ (fun a b : ℝ≥0∞ => (a ^ 2 + b ^ 2) ^ (1/2:ℝ)) (hn _ _ hp) (hn _ _ hd)

end Curvature.LowReference.ExportGeometry
