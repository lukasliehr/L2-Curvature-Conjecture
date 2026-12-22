import Curvature.Optical.Massive.FaceTraces.Tensor
import Curvature.Optical.Massive.Slice.Morrey.Product

/-!
# Weak spatial derivative of a tensor product

In `st:fd110-1:face-traces`, differentiate a smooth covector times a
weakly differentiable block in the fixed frame. The first index is
the coordinate derivative, followed by the covector slot. This
avoids any compatibility assumption on a later constant matrix.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X)
open Sobolev (L2Class Hs Gradient axis HasWeakGradient HasWeakDeriv classicalGradient)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

abbrev Z₁ := Hs.realSpace 1 2 X

namespace Product

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {f : X → X} {z : Z} {z₁ : Z₁}

theorem axis_smooth (hf : ContDiff ℝ ∞ f) (j : Fin 2) :
    ContDiff ℝ ∞ (fun x => f x j) :=
  (EuclideanSpace.proj j : X →L[ℝ] ℝ).contDiff.comp hf

theorem axis_deriv (hf : ContDiff ℝ ∞ f) (x : X) (i j : Fin 2) :
    fderiv ℝ (fun y => f y j) x (EuclideanSpace.single i 1) = classicalGradient f x i j := by
  let T := (EuclideanSpace.proj j : X →L[ℝ] ℝ)
  change fderiv ℝ (T ∘ f) x (axis i) = _
  rw [fderiv_comp _ T.differentiableAt (hf.differentiable (by simp) x),
    T.fderiv,ContinuousLinearMap.comp_apply]
  rfl

theorem gradient_mem (hf : ContDiff ℝ ∞ f)
    (he : ⇑(Hs.realPhysical zero_le_one z₁) =ᵐ[volume] f) :
    MemLp (classicalGradient f) 2 volume ∧
      eLpNorm (classicalGradient f) 2 volume ≤ ‖z₁‖ₑ := by
  obtain ⟨g,hg⟩ := Hs.real_exists_gradient z₁
  have hw : HasWeakGradient ⊤ (Hs.realPhysical zero_le_one z₁) (classicalGradient f) := by
    refine ⟨hg.1,fun i => ?_⟩
    exact (Sobolev.hasWeakDeriv_of_contDiffOn
      (μ := volume) (Ω := ⊤) (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffOn
      (axis i)).congr (ae_restrict_of_ae he.symm) EventuallyEq.rfl
  have ha := hg.unique hw
  rw [Opens.coe_top,Measure.restrict_univ] at ha
  have hs : ‖g‖ ≤ ‖z₁‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Hs.real_norm_one_sq hg]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨(Lp.memLp g).ae_eq ha,?_⟩
  rw [← eLpNorm_congr_ae ha,← Lp.enorm_def]
  exact enorm_le_iff_norm_le.mpr hs

def derivative (f : X → X) (u : X → W) (g : X → G W) (x : X) : G (G W) :=
  WithLp.toLp 2 fun i => Block.insert (f x) (g x i) +
    Block.insert (classicalGradient f x i) (u x)

theorem product_weak (hf : ContDiff ℝ ∞ f) {u : X → W} {g : X → G W}
    (hu : HasWeakGradient ⊤ u g) :
    HasWeakGradient ⊤ (fun x => Block.insert (f x) (u x)) (derivative f u g) := by
  have h (i : Fin 2) : HasWeakDeriv volume ⊤ [axis i]
      (fun x => Block.insert (f x) (u x)) (fun x => derivative f u g x i) := by
    let T (a : Fin 2) : W →L[ℝ] G W := (Block.insert (axis a)).restrictScalars ℝ
    have hh (a) := ((hu.2 i).mul_cutoff (axis_smooth hf a).contDiffOn).postcomp (T a)
    refine ((hh 0).add (hh 1)).congr (.of_forall fun x => ?_) (.of_forall fun x => ?_)
    · apply PiLp.ext
      intro j
      fin_cases j <;> simp [Function.comp_apply,T,Block.insert_apply,
        axis]
    · apply PiLp.ext
      intro j
      fin_cases j <;> simp [Function.comp_apply,T,derivative,
        Block.insert_apply,axis_deriv hf,axis]
  exact ⟨(h 0).source,h⟩

omit [CompleteSpace W] in
theorem derivative_bound (f : X → X) (u : X → W) (g : X → G W) (x : X) :
    ‖derivative f u g x‖ ≤ ‖f x‖ * ‖g x‖ + ‖classicalGradient f x‖ * ‖u x‖ := by
  let A : G (G W) := WithLp.toLp 2 fun i => Block.insert (f x) (g x i)
  let B : G (G W) := WithLp.toLp 2 fun i => Block.insert (classicalGradient f x i) (u x)
  have ha : ‖A‖ = ‖f x‖ * ‖g x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Sobolev.gradient_norm_sq,mul_pow,Sobolev.gradient_norm_sq (g x),Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      change ‖Block.insert (f x) (g x i)‖^2 = _
      rw [insert_norm,mul_pow]
  have hb : ‖B‖ = ‖classicalGradient f x‖ * ‖u x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Sobolev.gradient_norm_sq,mul_pow,Sobolev.gradient_norm_sq (classicalGradient f x),Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      change ‖Block.insert (classicalGradient f x i) (u x)‖^2 = _
      rw [insert_norm,mul_pow]
  exact (norm_add_le A B).trans_eq (congrArg₂ (· + ·) ha hb)

end Product
end Curvature.Optical.Massive.FaceTraces
