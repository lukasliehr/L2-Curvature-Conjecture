import Curvature.Weighted.Anchored.Basic
import Curvature.Weighted.EllipticNorms.Arrays
import Curvature.Elliptic.QuotientEnergy.Identity

/-!
# Differentiating the weak equations and eliminating harmonic errors

For `st:fd204-1:anchored-correction`, all mixed derivatives are
commuted on the scalar compact tests. A harmonic H¹ function vanishes
by testing against its own homogeneous Sobolev class.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Anchored

open Sobolev (axis HasWeakDeriv testD integrable_test_smul)
open Elliptic.QuotientEnergy (pair_test extend_test_identity)

def dTest (i : Fin 3) (φ : Test) : Test := testD [axis i] φ

theorem dTest_apply (i : Fin 3) (φ : Test) (x : X) :
    dTest i φ x = fderiv ℝ φ x (axis i) := Sobolev.testD_cons _ [] _ _

theorem commute (i j : Fin 3) (φ : Test) :
    dTest i (dTest j φ) = dTest j (dTest i φ) :=
  Sobolev.testD_perm (List.Perm.swap _ _ []) φ

def pairing (f : X → ℝ) (φ : Test) : ℝ := ∫ x, φ x * f x

def testedLap (f : X → ℝ) (φ : Test) : ℝ :=
  ∑ i, pairing f (dTest i (dTest i φ))

variable {f g : X → ℝ} {i : Fin 3}

theorem pairing_congr (he : f =ᵐ[volume] g) (φ : Test) :
    pairing f φ = pairing g φ :=
  integral_congr_ae (he.mono fun _ hx => congrArg (_ * ·) hx)

theorem pairing_add (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) (φ : Test) :
    pairing (f+g) φ = pairing f φ + pairing g φ := by
  simp only [pairing,Pi.add_apply,mul_add]
  exact integral_add (integrable_test_smul (hf.locallyIntegrableOn _) φ)
    (integrable_test_smul (hg.locallyIntegrableOn _) φ)

theorem pairing_neg (f : X → ℝ) (φ : Test) : pairing (-f) φ = -pairing f φ := by
  simp only [pairing,Pi.neg_apply,mul_neg,integral_neg]

theorem pairing_sum (u : Fin 3 → X → ℝ) (hu : ∀ i, LocallyIntegrable (u i)) (φ : Test) :
    pairing (fun x => ∑ i, u i x) φ = ∑ i, pairing (u i) φ := by
  simp only [pairing,Finset.mul_sum]
  exact integral_finsetSum _ fun i _ =>
    integrable_test_smul ((hu i).locallyIntegrableOn _) φ

theorem pairing_partial (hf : HasWeakDeriv volume ⊤ [axis i] f g) (φ : Test) :
    pairing g φ = -pairing f (dTest i φ) := by
  simpa only [pairing,dTest,smul_eq_mul,List.length_singleton,pow_one,neg_one_mul]
    using hf.equation φ

theorem testedLap_partial (hf : HasWeakDeriv volume ⊤ [axis i] f g) (φ : Test) :
    testedLap g φ = -testedLap f (dTest i φ) := by
  rw [testedLap,testedLap,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pairing_partial hf,commute i j,commute i j]

/-- Scalar H¹ membership written with separate coordinate representatives. -/
def First (f : X → ℝ) : Prop :=
  MemLp f 2 volume ∧ ∀ j : Fin 3, ∃ v, HasWeakDeriv volume ⊤ [axis j] f v ∧ MemLp v 2 volume

theorem First.add (hf : First f) (hg : First g) : First (f+g) := by
  refine ⟨hf.1.add hg.1,fun j => ?_⟩
  obtain ⟨u,hu,hu'⟩ := hf.2 j
  obtain ⟨v,hv,hv'⟩ := hg.2 j
  exact ⟨u+v,hu.add hv,hu'.add hv'⟩

theorem First.neg (hf : First f) : First (-f) := by
  refine ⟨hf.1.neg,fun j => ?_⟩
  obtain ⟨u,hu,hu'⟩ := hf.2 j
  refine ⟨-u,?_,hu'.neg⟩
  simpa only [neg_smul,one_smul] using! hu.smul (-1)

theorem First.sum (u : Fin 3 → X → ℝ) (hu : ∀ i, First (u i)) :
    First (fun x => ∑ i, u i x) := by
  simp only [Fin.sum_univ_three]
  exact ((hu 0).add (hu 1)).add (hu 2)

theorem First.integrable (hf : First f) : LocallyIntegrable f := hf.1.locallyIntegrable (by norm_num)

theorem First.harmonic_zero (hf : First f) (he : ∀ φ, testedLap f φ = 0) :
    f =ᵐ[volume] 0 := by
  obtain ⟨G,hd,hm,_,_,u,hu,hG⟩ := Sobolev.Homogeneous.h1_l6_of_partials ℝ hf.1 hf.2
  have ht (φ : Test) : (∫ x, ⟪G x,Sobolev.classicalGradient φ x⟫) = 0 := by
    rw [pair_test (hm.locallyIntegrable (by norm_num) |>.locallyIntegrableOn _) φ]
    trans -testedLap f φ
    · rw [testedLap,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => pairing_partial (hd.2 i) (dTest i φ)
    · rw [he,neg_zero]
  have hid := extend_test_identity hm ht u
  have hz : ⟪u.gradient,u.gradient⟫ = 0 := by
    rw [L2.inner_def,← hid]
    exact integral_congr_ae (hG.mono fun _ hx => congrArg (fun w : X => ⟪w,_⟫) hx)
  have he' := (Sobolev.Homogeneous.DotH1.zero_iff_gradient_zero ℝ u).mpr
    (inner_self_eq_zero.mp hz)
  rw [he'] at hu
  exact hu.symm.trans (Lp.coeFn_zero _ _ _)

end Curvature.Weighted.Anchored
