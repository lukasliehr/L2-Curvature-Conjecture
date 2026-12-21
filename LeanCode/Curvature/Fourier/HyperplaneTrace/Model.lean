import Curvature.Sobolev.RealSobolev
import Curvature.Sobolev.Operators
import Curvature.Sobolev.ThreeSmooth
import Curvature.Sharp.ClassicalWeak
import Curvature.Fourier.TimeSlices.Trace.Limit
import Curvature.Weighted.WeakCalculus.Partial
import Curvature.Fourier.TimeSlices.Representative
import Curvature.Fourier.ProductL2
import Mathlib.Analysis.Distribution.TestFunction

/-!
# The order-one realization shared by both trace theorems

The norm identity and density in `sc:fourier:hyperplane-trace` and
`st:fourier:graph-trace` are the same in both fields. Keep the
physical and weak-gradient representatives in the given target.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real ContDiff Distributions Topology SchwartzMap
noncomputable section

namespace Curvature.Fourier.HyperplaneTrace
open Sobolev (L2Class Domain Hs Gradient axis HasWeakGradient classicalGradient)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def constant : ℝ := √(1/2)

theorem constant_nonneg : 0 ≤ constant := Real.sqrt_nonneg _
theorem constant_sq : constant ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
theorem constant_eq : constant = (2:ℝ)^(-(1/2:ℝ)) := by
  rw [constant,one_div,Real.sqrt_inv,Real.rpow_neg (by norm_num),Real.sqrt_eq_rpow,one_div]

abbrev Test (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : Opens (Domain d)), E)

variable {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {d : ℕ}

def schwartz (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] :
    Test d E →ₗ[𝕜] 𝓢(Domain d,E) where
  toFun φ := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

structure Model (𝕜 : Type*) (d : ℕ) (E X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  core : Test d E →ₗ[𝕜] X
  dense : DenseRange core
  read : X →L[𝕜] L2Class d E
  injective : Function.Injective read
  value : ∀ φ, ⇑(read (core φ)) =ᵐ[volume] φ
  exists_grad : ∀ x : X, ∃ G : L2Class d (Gradient d E), HasWeakGradient ⊤ (read x) G
  norm : ∀ {x : X} {G : L2Class d (Gradient d E)}, HasWeakGradient ⊤ (read x) G →
    ‖x‖^2 = ‖read x‖^2 + ‖G‖^2

namespace Model
variable (M : Model 𝕜 d E X)

def grad (x : X) : L2Class d (Gradient d E) := (M.exists_grad x).choose

theorem weak (x : X) : HasWeakGradient ⊤ (M.read x) (M.grad x) :=
  (M.exists_grad x).choose_spec

theorem identity (x : X) : ‖x‖^2 = ‖M.read x‖^2 + ‖M.grad x‖^2 := M.norm (M.weak x)

theorem grad_bound (x : X) : ‖M.grad x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [M.identity]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem grad_continuous : Continuous M.grad := by
  refine (show LipschitzWith 1 M.grad from lipschitzWith_iff_dist_le_mul.mpr ?_).continuous
  intro u v
  have hh : HasWeakGradient ⊤ (M.read (u-v)) (M.grad u - M.grad v : L2Class d (Gradient d E)) := by
    refine ⟨(M.weak _).1,fun i => ?_⟩
    have hu := Sobolev.HasWeakDeriv.add ((M.weak u).2 i)
      (Sobolev.HasWeakDeriv.smul ((M.weak v).2 i) (-1))
    refine hu.congr (ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
    · rw [map_sub]
      filter_upwards [Lp.coeFn_sub (M.read u) (M.read v)] with x hx
      rw [hx,Pi.sub_apply,neg_one_smul,sub_eq_add_neg]
    · filter_upwards [Lp.coeFn_sub (M.grad u) (M.grad v)] with x hx
      rw [hx,Pi.sub_apply,PiLp.sub_apply,neg_one_smul,sub_eq_add_neg]
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [M.norm hh]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem classical [CompleteSpace E] (φ : Test d E) :
    ⇑(M.grad (M.core φ)) =ᵐ[volume] classicalGradient φ := by
  have he (j : Fin d) : ∀ᵐ x ∂volume,
      M.grad (M.core φ) x j = fderiv ℝ φ x (axis j) := by
    have hh := Sobolev.HasWeakDeriv.eq_of_source ((M.weak (M.core φ)).2 j)
      (Sharp.classical_weak (Ω := ⊤) (φ.contDiff.of_le (by simp)).contDiffOn j)
      (ae_restrict_of_ae (M.value φ))
    rwa [Opens.coe_top,Measure.restrict_univ] at hh
  exact (ae_all_iff.mpr he).mono fun _ hx => PiLp.ext hx

theorem norm_core [CompleteSpace E] (φ : Test d E) :
    ‖M.core φ‖^2 =
      (eLpNorm φ 2 volume).toReal^2 + (eLpNorm (classicalGradient φ) 2 volume).toReal^2 := by
  rw [M.identity,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (M.value φ),
    eLpNorm_congr_ae (M.classical φ)]

theorem unique {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {A B : X →L[𝕜] Y} (h : ∀ φ, A (M.core φ) = B (M.core φ)) : A = B :=
  ContinuousLinearMap.ext fun x => M.dense.induction_on x
    (isClosed_eq A.continuous B.continuous) h

end Model

section Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
attribute [local instance 50] InnerProductSpace.complexToReal

def complexTest (s : ℝ) : Test d F →ₗ[ℂ] Hs s d F :=
  (Hs.ofSchwartz s).toLinearMap.comp (schwartz ℂ)

theorem complex_value {s : ℝ} (hs : 0 ≤ s) (φ : Test d F) :
    ⇑(Hs.physical hs (complexTest s φ)) =ᵐ[volume] φ := by
  change ⇑(Hs.physical hs (Hs.ofSchwartz s (schwartz ℂ φ))) =ᵐ[volume] _
  rw [Hs.physical_ofSchwartz]
  exact (schwartz ℂ φ).coeFn_toLp 2

def complexModel (d : ℕ) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] : Model ℂ d F (Hs 1 d F) where
  core := complexTest 1
  dense := by
    refine (Hs.dense_compact_physical (F := F) 1 d).mono ?_
    rintro _ ⟨φ,hφ,rfl⟩
    exact ⟨⟨φ,φ.smooth ⊤,hφ,subset_univ _⟩,congrArg (Hs.ofSchwartz 1) (by ext; rfl)⟩
  read := Hs.physical zero_le_one
  injective := Hs.physical_injective _
  value := complex_value _
  exists_grad := Hs.exists_gradient
  norm := Hs.norm_one_sq

end Complex

section Real
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def realTest (s : ℝ) : Test d F →ₗ[ℝ] Hs.realSpace s d F :=
  (Hs.ofRealSchwartz s).toLinearMap.comp (schwartz ℝ)

theorem real_value {s : ℝ} (hs : 0 ≤ s) (φ : Test d F) :
    ⇑(Hs.realPhysical hs (realTest s φ)) =ᵐ[volume] φ := by
  change ⇑(Hs.realPhysical hs (Hs.ofRealSchwartz s (schwartz ℝ φ))) =ᵐ[volume] _
  rw [Hs.realPhysical_ofSchwartz]
  exact (schwartz ℝ φ).coeFn_toLp 2

def realModel (d : ℕ) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] : Model ℝ d F (Hs.realSpace 1 d F) where
  core := realTest 1
  dense := by
    refine (Hs.dense_real_compact (d := d) (E := F) 1).mono ?_
    rintro _ ⟨φ,hφ,rfl⟩
    exact ⟨⟨φ,φ.smooth ⊤,hφ,subset_univ _⟩,congrArg (Hs.ofRealSchwartz 1) (by ext; rfl)⟩
  read := Hs.realPhysical zero_le_one
  injective := Hs.realPhysical_injective _
  value := real_value _
  exists_grad := Hs.real_exists_gradient
  norm := Hs.real_norm_one_sq

end Real
end Curvature.Fourier.HyperplaneTrace
