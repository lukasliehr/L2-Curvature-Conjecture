import Curvature.Sharp.MixedL4.Band
import Curvature.Sharp.Lists.Projection
import Curvature.Sharp.Euclidean.Tuples
import Curvature.Sharp.ClassicalWeak

/-!
# Commuting the weak derivatives with a spatial block

Pass the weak equation through the Fourier multiplier in a single
coordinate. In a real list, complexification commutes with the
orthonormal coordinate projections and with the real block.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Sharp.MixedL4
open Sobolev (L2Class Gradient HasWeakDeriv HasWeakGradient axis embedL2)
open Euclidean (component component_ae)
variable (C : Cutoff) (j : ℕ)

theorem weak_partial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {f g : L2Class 2 E} {i : Fin 2} (h : HasWeakDeriv volume ⊤ [axis i] f g) :
    HasWeakDeriv volume ⊤ [axis i] (project C j f) (project C j g) := by
  apply (Sobolev.weak_coordinate_fourier i _ _).mpr
  filter_upwards [project_fourier C j f,project_fourier C j g,
    (Sobolev.weak_coordinate_fourier i _ _).mp h] with ξ hf hg he
  rw [hg,he,hf,smul_comm (p C j ξ),smul_comm (p C j ξ)]

theorem weak {f : L2Class 2 ℂ} {g : L2Class 2 (Gradient 2 ℂ)}
    (h : HasWeakGradient ⊤ f g) :
    HasWeakGradient ⊤ (project C j f) (project C j g) := by
  refine ⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun i => ?_⟩
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have he (v : L2Class 2 (Gradient 2 ℂ)) :
      ⇑(coordinateLp b i v) =ᵐ[volume] fun x => v x i := by
    simpa only [b,EuclideanSpace.basisFun_repr] using coordinateLp_apply b i v
  have hp := weak_partial C j ((h.2 i).congr .rfl (ae_restrict_of_ae (he g).symm))
  rw [← coordinate_project] at hp
  exact hp.congr .rfl (ae_restrict_of_ae (he _))

theorem component_project {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b : OrthonormalBasis ι ℝ E) (i : ι) (v : L2Class 2 E) :
    component b i (realProject C j v) = project C j (component b i v) := by
  rw [component,embed_realProject,coordinate_project]
  rfl

theorem real_coordinate {g : L2Class 2 (Gradient 2 ℝ)} {v : L2Class 2 ℝ}
    {i : Fin 2} (he : ⇑v =ᵐ[volume] fun x => g x i) :
    ⇑(realProject C j v) =ᵐ[volume] fun x => realProject C j g x i := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let a := OrthonormalBasis.singleton Unit ℝ
  have hi (G : L2Class 2 (Gradient 2 ℝ)) :
      ⇑(component b i G) =ᵐ[volume] fun x => (G x i : ℂ) := by
    simpa only [b,EuclideanSpace.basisFun_repr] using component_ae b i G
  have h₀ (V : L2Class 2 ℝ) : ⇑(component a () V) =ᵐ[volume] fun x => (V x : ℂ) := by
    simpa only [a,OrthonormalBasis.singleton_repr] using component_ae a () V
  have hh : component a () v = component b i g :=
    Lp.ext ((h₀ v).trans ((he.fun_comp Complex.ofReal).trans (hi g).symm))
  have hs := h₀ (realProject C j v)
  rw [component_project,hh,← component_project] at hs
  exact (hs.symm.trans (hi _)).mono fun _ hx => Complex.ofReal_injective hx

theorem real_weak {f : L2Class 2 ℝ} {g : L2Class 2 (Gradient 2 ℝ)}
    (h : HasWeakGradient ⊤ f g) :
    HasWeakGradient ⊤ (realProject C j f) (realProject C j g) := by
  refine ⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun i => ?_⟩
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i
  have he : ⇑(L.compLp g) =ᵐ[volume] fun x => g x i := L.coeFn_compLp g
  have hh := (h.2 i).congr .rfl (ae_restrict_of_ae he.symm)
  have hc := weak_partial C j ((Sobolev.weakDeriv_embedL2_iff _ _ _).mpr hh)
  rw [← embed_realProject,← embed_realProject] at hc
  exact ((Sobolev.weakDeriv_embedL2_iff _ _ _).mp hc).congr .rfl
    (ae_restrict_of_ae (real_coordinate C j he))

theorem commute {f : L2Class 2 ℂ} {g : L2Class 2 (Gradient 2 ℂ)}
    (h : HasWeakGradient ⊤ f g) :
    bandGradient 1 j ℂ (project C j f) = project C j g := by
  have hv := project_localized C j f
  have hw : HasWeakGradient ⊤ (project C j f) (bandGradient 1 j ℂ (project C j f)) := by
    refine ⟨(weak C j h).1,fun i => ?_⟩
    have hc := classical_weak (Ω := ⊤) (hv.rep_smooth.of_le (by simp)).contDiffOn i
    exact hc.congr (ae_restrict_of_ae hv.rep_ae) (ae_restrict_of_ae
      (hv.gradient_ae.mono fun _ he => congrArg (fun z : Gradient 2 ℂ => z i) he))
  have hh := hw.unique (weak C j h)
  rw [show (↑(⊤ : Opens X) : Set X) = univ from rfl,Measure.restrict_univ] at hh
  exact Lp.ext hh

theorem real_commute {f : L2Class 2 ℝ} {g : L2Class 2 (Gradient 2 ℝ)}
    (h : HasWeakGradient ⊤ f g) :
    realBandGradient 1 j ℝ (realProject C j f) = realProject C j g := by
  have hv := realProject_localized C j f
  have hw : HasWeakGradient ⊤ (realProject C j f) (realBandGradient 1 j ℝ (realProject C j f)) := by
    refine ⟨(real_weak C j h).1,fun i => ?_⟩
    have hc := classical_weak (Ω := ⊤) (hv.rep_smooth.of_le (by simp)).contDiffOn i
    exact hc.congr (ae_restrict_of_ae hv.rep_ae) (ae_restrict_of_ae
      (hv.gradient_ae.mono fun _ he => congrArg (fun z : Gradient 2 ℝ => z i) he))
  have hh := hw.unique (real_weak C j h)
  rw [show (↑(⊤ : Opens X) : Set X) = univ from rfl,Measure.restrict_univ] at hh
  exact Lp.ext hh

end Curvature.Sharp.MixedL4
