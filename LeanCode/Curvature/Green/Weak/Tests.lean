import Curvature.Green.Weak.Local

/-!
# Real chart tests for a weak differential

The two terms are integrable before the weak identity is imposed.
The restricted Lebesgue integral agrees with the ambient test integral
because each test and each derivative is supported inside the open chart.

See `st:green:conventions`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Distributions
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
open Sobolev (HasWeakDeriv axis testD testD_cons testD_nil test_integral_eq integrable_test_smul)

local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {O : Set M} {f : M → ℝ} {q : Covector M} {χ : OpenPartialHomeomorph M X}

theorem integrable_tests (hf : LocalLp (volumeMeasure hg) O 1 f)
    (hq : CovectorLocalLp hg O 1 q) (hχ : χ ∈ maximalAtlas I ∞ M) (hs : χ.source ⊆ O)
    (i : Fin 3) (φ : 𝓓(⟨χ.target,χ.open_target⟩, ℝ)) :
    IntegrableOn (fun y => entries χ q y i * φ y) χ.target volume ∧
    IntegrableOn (fun y => f (χ.symm y) * fderiv ℝ φ y (axis i)) χ.target volume := by
  have hc := (localLp_one_iff χ.open_target).mp (hf.chart hχ hs)
  have he := (localLp_one_iff χ.open_target).mp (hq.chart hχ hs i)
  constructor
  · simpa only [smul_eq_mul,mul_comm] using (integrable_test_smul he φ).integrableOn
      (s := χ.target)
  · simpa only [smul_eq_mul,mul_comm,testD_cons,testD_nil,Function.comp_apply] using
      (integrable_test_smul hc (testD [axis i] φ)).integrableOn (s := χ.target)

omit [T2Space M] in
theorem WeakDifferential.equation (h : WeakDifferential hg O f q)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hs : χ.source ⊆ O) (i : Fin 3)
    (φ : 𝓓(⟨χ.target,χ.open_target⟩, ℝ)) :
    (∫ y in χ.target, entries χ q y i * φ y) =
      -(∫ y in χ.target, f (χ.symm y) * fderiv ℝ φ y (axis i)) := by
  have he := (h.chart χ hχ hs i).equation φ
  rw [← test_integral_eq φ,← test_integral_eq (testD [axis i] φ)] at he
  simpa only [smul_eq_mul,List.length_singleton,pow_one,neg_one_mul,mul_comm,
    testD_cons,testD_nil,Function.comp_apply] using! he

theorem weakDifferential_iff (ho : IsOpen O) (hf : LocalLp (volumeMeasure hg) O 1 f)
    (hq : CovectorLocalLp hg O 1 q) :
    WeakDifferential hg O f q ↔
      ∀ χ ∈ maximalAtlas I ∞ M, χ.source ⊆ O → ∀ i : Fin 3,
        ∀ φ : 𝓓(⟨χ.target,χ.open_target⟩, ℝ),
          (∫ y in χ.target, entries χ q y i * φ y) =
            -(∫ y in χ.target, f (χ.symm y) * fderiv ℝ φ y (axis i)) := by
  refine ⟨fun h _ hχ => h.equation hχ,fun he => ⟨ho,hf,hq,?_⟩⟩
  intro χ hχ hs i
  refine ⟨(localLp_one_iff χ.open_target).mp (hf.chart hχ hs),
    (localLp_one_iff χ.open_target).mp (hq.chart hχ hs i),fun φ => ?_⟩
  rw [← test_integral_eq φ,← test_integral_eq (testD [axis i] φ)]
  simpa only [smul_eq_mul,List.length_singleton,pow_one,neg_one_mul,mul_comm,
    testD_cons,testD_nil,Function.comp_apply] using! he χ hχ hs i φ

end Curvature.Green
