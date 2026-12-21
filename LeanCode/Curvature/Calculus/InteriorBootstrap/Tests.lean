import Curvature.Calculus.InteriorBootstrap.Local

/-!
# Differentiating a local divergence identity

The volume restriction can be removed after multiplying by a
compact test. Differentiate by moving a direction onto that test
and commute its two directions before returning to the flux.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Calculus.InteriorBootstrap
open Sobolev Mixed Weighted
open Elliptic.DifferenceQuotient (Coefficient coord coord_smoothOn applyField WeakDivergence local_hessian)


def pair {Ω : Region} (u : X → ℝ) (φ : 𝓓(Ω, ℝ)) := ∫ x, φ x • u x

def Tested (Ω : Region) (F : X → X) (f : X → ℝ) :=
  ∀ φ : 𝓓(Ω, ℝ), (∑ i, pair (fun x => F x i) (testD [axis i] φ)) = -pair f φ

variable {Ω : Region} {m : ℕ} {u v f A b : X → ℝ} {F G : X → X}
    {q : X → Coefficient 3}

theorem pair_add (hu : LocalL2 Ω u) (hv : LocalL2 Ω v) (φ : 𝓓(Ω, ℝ)) :
    pair (fun x => u x + v x) φ = pair u φ + pair v φ := by
  simp only [pair,smul_add]
  exact integral_add (integrable_test_smul hu.locallyIntegrable φ)
    (integrable_test_smul hv.locallyIntegrable φ)

theorem pair_sub (hu : LocalL2 Ω u) (hv : LocalL2 Ω v) (φ : 𝓓(Ω, ℝ)) :
    pair (fun x => u x - v x) φ = pair u φ - pair v φ := by
  simp only [pair,smul_sub]
  exact integral_sub (integrable_test_smul hu.locallyIntegrable φ)
    (integrable_test_smul hv.locallyIntegrable φ)

theorem pair_deriv {i : Fin 3} (h : HasWeakDeriv volume Ω [axis i] u v) (φ : 𝓓(Ω, ℝ)) :
    pair v φ = -pair u (testD [axis i] φ) := by
  simpa only [pair,List.length_singleton,pow_one,neg_one_smul] using h.equation φ

theorem weak_iff (hF : ∀ i, LocalL2 Ω (fun x => F x i)) :
    WeakDivergence Ω F f ↔ Tested Ω F f := by
  have he (φ : 𝓓(Ω, ℝ)) :
      (∫ x in (Ω : Set X), ⟪F x,Elliptic.DifferenceQuotient.gradient φ x⟫) =
        ∑ i, pair (fun x => F x i) (testD [axis i] φ) := by
    have hh (i : Fin 3) : Integrable
        (fun x => testD [axis i] φ x • F x i) :=
      integrable_test_smul (hF i).locallyIntegrable _
    simp only [pair]
    simp_rw [← test_integral_eq _ _ volume]
    rw [← integral_finsetSum _ (fun i _ => (hh i).integrableOn)]
    apply setIntegral_congr_fun Ω.isOpen.measurableSet
    intro x _
    dsimp only
    rw [real_inner_comm]
    simp only [PiLp.inner_apply,Real.inner_apply,testD_cons,testD_nil,smul_eq_mul]
    rfl
  have he' (φ : 𝓓(Ω, ℝ)) :
      (∫ x in (Ω : Set X), f x * φ x) = pair f φ := by
    rw [pair,← test_integral_eq]
    simp only [smul_eq_mul,mul_comm]
  unfold WeakDivergence Tested
  simp_rw [he,he']

theorem pair_div (hF : ∀ i, LocalSobolev Ω 1 (fun x => F x i)) (φ : 𝓓(Ω, ℝ)) :
    pair (div Ω F) φ = -∑ i, pair (fun x => F x i) (testD [axis i] φ) := by
  have he (i : Fin 3) : HasWeakDeriv volume Ω [axis i] (fun x => F x i)
      (part Ω i (fun x => F x i)) := (hF i).first_weak i
  simp only [pair,div,Finset.smul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_test_smul (he i).target φ),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => pair_deriv (he i) φ

theorem Tested.ae (h : Tested Ω F f) (hF : ∀ i, LocalSobolev Ω 1 (fun x => F x i))
    (hf : LocalL2 Ω f) : div Ω F =ᵐ[vol Ω] f := by
  have hh : HasWeakDeriv volume Ω [] f (div Ω F) := by
    refine ⟨hf.locallyIntegrable,(local_div hF).localL2.locallyIntegrable,fun φ => ?_⟩
    simp only [testD_nil,List.length_nil,pow_zero,one_smul]
    exact (pair_div hF φ).trans (by rw [h,neg_neg]; rfl)
  exact hh.unique (HasWeakDeriv.refl hf.locallyIntegrable)

theorem Tested.diff (h : Tested Ω F f) (hf : LocalSobolev Ω 1 f) (k : Fin 3)
    (hd : ∀ i, HasWeakDeriv volume Ω [axis k] (fun x => F x i) (fun x => G x i)) :
    Tested Ω G (part Ω k f) := by
  intro φ
  have hp (i : Fin 3) :
      pair (fun x => G x i) (testD [axis i] φ) =
        -pair (fun x => F x i) (testD [axis i] (testD [axis k] φ)) := by
    rw [pair_deriv (hd i),← testD_append,← testD_append,
      show [axis k] ++ [axis i] = [axis k,axis i] from rfl,
      testD_perm (List.Perm.swap _ _ []) φ]
    rfl
  simp only [hp,Finset.sum_neg_distrib,h (testD [axis k] φ)]
  exact congrArg Neg.neg ((pair_deriv (hf.first_weak k) φ).symm)

theorem Tested.subtract (h : Tested Ω (fun x => F x + G x) f)
    (hF : ∀ i, LocalL2 Ω (fun x => F x i))
    (hG : ∀ i, LocalSobolev Ω 1 (fun x => G x i)) (hf : LocalL2 Ω f) :
    Tested Ω F (fun x => f x - div Ω G x) := by
  intro φ
  have he := h φ
  simp only [PiLp.add_apply] at he
  simp_rw [fun i => pair_add (hF i) (hG i).localL2 (testD [axis i] φ)] at he
  rw [Finset.sum_add_distrib] at he
  rw [pair_sub hf (local_div hG).localL2,pair_div hG]
  linarith

end Curvature.Calculus.InteriorBootstrap
