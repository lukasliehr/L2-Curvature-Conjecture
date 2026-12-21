import Curvature.FIO.Coupled.Fourier
import Curvature.Sobolev.Homogeneous
import Curvature.Sobolev.Gradient
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Scalar homogeneous energy and the first-order inclusion

For `sc:fio:homogeneous-target`, the L⁶ representative and the
tuple of weak derivatives are the ones in the homogeneous completion.
Every H¹ class is included by its actual physical representative.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff Distributions
noncomputable section

namespace Curvature.FIO.Homogeneous
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)
open Sobolev.Homogeneous (Gradients DotH1 Test equivalence ι)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

abbrev Dot := DotH1 ℂ ℂ
abbrev First := Hs 1 3 ℂ

def gradient : Dot →L[ℂ] Gradients ℂ :=
  (Sobolev.Homogeneous.gradientClosure ℂ ℂ).subtypeL.comp
    (equivalence ℂ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap

def component (j : Fin 3) : Dot →L[ℂ] Scalar :=
  ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) j).compLpL 2 volume).comp gradient

theorem component_ae (j : Fin 3) (v : Dot) :
    ⇑(component j v) =ᵐ[volume] fun x => v.gradient x j :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) j).coeFn_compLpL v.gradient

theorem component_weak (j : Fin 3) (v : Dot) :
    HasWeakDeriv volume ⊤ [axis j] v.value (component j v) :=
  (v.weak.2 j).congr EventuallyEq.rfl (ae_restrict_of_ae (component_ae j v).symm)

theorem norm_sq (v : Dot) : ‖v‖^2 = ∑ j, ‖component j v‖^2 :=
  Sobolev.l2_gradient_norm_sq v.gradient (fun j => component j v) (fun j => component_ae j v)

theorem ext {v w : Dot} (h : ⇑v.value =ᵐ[volume] ⇑w.value) : v = w := by
  apply (equivalence ℂ ℂ).symm.injective
  apply Sobolev.Homogeneous.J_injective ℂ
  rw [← DotH1.value_toCompletion,← DotH1.value_toCompletion] at h
  exact Lp.ext h

theorem weak_of_value {v : Dot} {f : Scalar} (hv : ⇑v.value =ᵐ[volume] ⇑f) (j : Fin 3) :
    HasWeakDeriv volume ⊤ [axis j] f (component j v) :=
  (component_weak j v).congr (ae_restrict_of_ae hv) EventuallyEq.rfl

theorem inclusion (u : First) :
    ∃ v : Dot, ⇑v.value =ᵐ[volume] ⇑(Hs.physical zero_le_one u) := by
  obtain ⟨G,hG⟩ := Hs.exists_gradient u
  obtain ⟨_,_,v,hv,_⟩ := Sobolev.Homogeneous.h1_l6 ℂ (G := G)
    (Lp.memLp (Hs.physical zero_le_one u)) hG.2 (memLp_piLp_iff.mp (Lp.memLp G))
  exact ⟨v,hv⟩

def includeH1 (u : First) : Dot := (inclusion u).choose

theorem includeH1_value (u : First) :
    ⇑(includeH1 u).value =ᵐ[volume] ⇑(Hs.physical zero_le_one u) :=
  (inclusion u).choose_spec

theorem includeH1_weak (u : First) (j : Fin 3) :
    HasWeakDeriv volume ⊤ [axis j] (Hs.physical zero_le_one u) (component j (includeH1 u)) :=
  weak_of_value (includeH1_value u) j

def test (φ : Test ℂ) : Dot := equivalence ℂ ℂ (ι ℂ φ)

theorem test_dense : DenseRange test :=
  (equivalence ℂ ℂ).surjective.denseRange.comp (Sobolev.Homogeneous.ι_dense ℂ)
    (equivalence ℂ ℂ).continuous

def testClass (φ : Test ℂ) : Scalar :=
  (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport (μ := volume) (p := 2)).toLp _

theorem test_value (φ : Test ℂ) : ⇑(test φ).value =ᵐ[volume] ⇑(testClass φ) := by
  rw [test,DotH1.value_equivalence,Sobolev.Homogeneous.J_ι]
  exact (Sobolev.Homogeneous.testValue_ae ℂ φ).trans
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport (μ := volume) (p := 2)).coeFn_toLp.symm

theorem constant (v : Dot) {c : ℂ} (h : ⇑v.value =ᵐ[volume] fun _ => c) : c = 0 :=
  Sobolev.Homogeneous.constant_zero v.value h

end Curvature.FIO.Homogeneous
