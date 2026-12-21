import Curvature.Harmonic.SmallCarrier.Basic
import Curvature.Geometry.Distance.Paths

/-!
# Length and distance under a change of carrier

For `sc:harmonic:radius-theorem`, the chain rule gives the same speed
before and after transport. Even at nondifferentiable parameters both
chosen derivatives vanish, since the inverse map is smooth as well.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.SmallCarrier

local notation "I" => 𝓘(ℝ, X)

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace X N] [IsManifold I ∞ M] [IsManifold I ∞ N]
    (e : Diffeomorph I I N M ∞) {g : BilinearField I M} (hg : IsRiemannian I g)

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem pull_roundtrip (g : BilinearField I M) : pull e.symm (pull e g) = g := by
  funext p
  have he : e ∘ e.symm = id := funext e.apply_symm_apply
  have hd := mfderiv_comp p (e.mdifferentiable (by simp) (e.symm p))
    (e.symm.mdifferentiable (by simp) p)
  rw [he,mfderiv_id] at hd
  ext u v
  rw [pull_apply,pull_apply]
  have h (u : TangentSpace I p) :
      mfderiv I I e (e.symm p) (mfderiv I I e.symm p u) = u :=
    DFunLike.congr_fun hd.symm u
  rw [h,h]
  exact congrArg (fun q => g q u v) (e.apply_symm_apply p)

theorem speed_eq (γ : ℝ → N) (t : ℝ) :
    hg.speed (e ∘ γ) t = (riemannian e hg).speed γ t := by
  rw [hg.speed_eq,(riemannian e hg).speed_eq,pull_apply]
  by_cases hd : MDifferentiableAt 𝓘(ℝ) I γ t
  · rw [mfderiv_comp _ (e.mdifferentiable (by simp) _) hd]
    rfl
  · have he : ¬MDifferentiableAt 𝓘(ℝ) I (e ∘ γ) t := by
      intro h
      have hh := (e.symm.mdifferentiable (by simp) _).comp t h
      rw [show e.symm ∘ (e ∘ γ) = γ from funext fun _ => e.symm_apply_apply _] at hh
      exact hd hh
    simp only [mfderiv_zero_of_not_mdifferentiableAt hd,
      mfderiv_zero_of_not_mdifferentiableAt he,zero_apply,map_zero]

theorem elength_eq (γ : ℝ → N) (a b : ℝ) :
    hg.elength (e ∘ γ) a b = (riemannian e hg).elength γ a b := by
  simp only [hg.elength_eq,(riemannian e hg).elength_eq,speed_eq e hg]

private theorem edist_le (x y : N) :
    hg.edist (e x) (e y) ≤ (riemannian e hg).edist x y := by
  by_contra! h
  obtain ⟨γ,hx,hy,hc,hl⟩ := (riemannian e hg).exists_smooth_lt h
  have hd : ContMDiffOn 𝓘(ℝ) I 1 (e ∘ γ) (Icc 0 1) :=
    (e.contMDiff.of_le (by simp)).comp_contMDiffOn hc
  have hh := hg.edist_le_elength zero_le_one hd
  rw [Function.comp_apply,Function.comp_apply,hx,hy,elength_eq e hg] at hh
  exact hl.not_ge hh

private theorem edist_congr {f : BilinearField I M} (hf : IsRiemannian I f)
    (h : f = g) (x y : M) : hf.edist x y = hg.edist x y := by
  subst f
  rfl

theorem edist_eq (x y : N) :
    (riemannian e hg).edist x y = hg.edist (e x) (e y) := by
  refine le_antisymm ?_ (edist_le e hg x y)
  have h := edist_le e.symm (riemannian e hg) (e x) (e y)
  rwa [e.symm_apply_apply,e.symm_apply_apply,edist_congr hg _ (pull_roundtrip e g)] at h

theorem ball_eq (x : N) (r : ℝ) :
    (riemannian e hg).spatialBall x r = e ⁻¹' hg.spatialBall (e x) r := by
  ext y
  simp only [IsRiemannian.spatialBall,mem_setOf_eq,mem_preimage,edist_eq e hg]

theorem ball_image (x : N) (r : ℝ) :
    e '' (riemannian e hg).spatialBall x r = hg.spatialBall (e x) r := by
  rw [ball_eq e hg]
  exact image_preimage_eq _ (show Function.Surjective e from e.surjective)

theorem closedBall_image (x : N) (r : ℝ) :
    e '' closedBall (riemannian e hg) x r = closedBall hg (e x) r := by
  have he : closedBall (riemannian e hg) x r = e ⁻¹' closedBall hg (e x) r := by
    ext y
    simp only [closedBall,mem_setOf_eq,mem_preimage,edist_eq e hg]
  rw [he]
  exact image_preimage_eq _ (show Function.Surjective e from e.surjective)

end Curvature.Harmonic.SmallCarrier
