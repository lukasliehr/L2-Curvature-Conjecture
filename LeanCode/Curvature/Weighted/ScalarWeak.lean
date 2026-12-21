import Curvature.Weighted.ScalarWeak.Local

/-!
# Scalar coordinate expression and weak pairing

Lemma 16.10 (`st:fm016-2:scalar-weak`). The flux divergence formula
and the weak derivative of each row are combined on the original
chart. Positive smooth density gives the same null sets for both
tests against the Lebesgue measure and tests in metric volume.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Geometric

open RicciCoordinates (Mat density flux part)
open Sobolev (HasWeakDeriv axis testD testD_cons test_separation integrable_test_smul)

variable {Ω : Region} {g : X → Mat 3} {V f u : X → ℝ} (hg : Metric Ω g)

include hg

theorem Metric.row_pair (u : X → ℝ) (φ : 𝓓(Ω,ℝ)) {x : X} (hx : x ∈ Ω) :
    ∑ i, testD [axis i] φ x • row Ω g u i x =
      density g x * pair g x (gradient Ω u x) (differential φ x) := by
  rw [pair,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row,smul_eq_mul,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi : (g x)⁻¹ i j = (g x)⁻¹ j i := (hg.symm hx).inv.apply j i
  rw [flux,hi,testD_cons,Sobolev.testD_nil]
  change part i (φ : X → ℝ) x * _ = density g x * (_ * _ * part i (φ : X → ℝ) x)
  ring

theorem Metric.parts (hu : LocalSobolev Ω 2 u) (φ : 𝓓(Ω,ℝ)) :
    (∫ x, laplace Ω g u x * φ x ∂measure Ω g) =
      -(∫ x, pair g x (gradient Ω u x) (differential φ x) ∂measure Ω g) := by
  have hh (i : Fin 3) := hg.row_weak hu i
  have hd (i : Fin 3) : IntegrableOn (fun x => φ x • rowD Ω g u i x) (Ω : Set X) volume :=
    (integrable_test_smul (hh i).target φ).integrableOn
  have hp (i : Fin 3) : IntegrableOn (fun x => testD [axis i] φ x • row Ω g u i x)
      (Ω : Set X) volume := (integrable_test_smul (hh i).source _).integrableOn
  rw [hg.integral,hg.integral]
  calc
    _ = ∫ x in (Ω : Set X), ∑ i, φ x • rowD Ω g u i x := by
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx => ?_
      rw [← Finset.smul_sum,hg.divergence_eq u hx,smul_eq_mul]
      ring
    _ = -(∫ x in (Ω : Set X), ∑ i, testD [axis i] φ x • row Ω g u i x) := by
      rw [integral_finsetSum _ (fun i _ => hd i),integral_finsetSum _ (fun i _ => hp i),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Sobolev.test_integral_eq,Sobolev.test_integral_eq,(hh i).equation φ]
      simp only [List.length_cons,List.length_nil,zero_add,pow_one,neg_one_smul]
    _ = _ := congrArg Neg.neg (setIntegral_congr_fun Ω.isOpen.measurableSet fun _ hx =>
      hg.row_pair u φ hx)

theorem Metric.weak_pairing (hv : LocalL2 Ω V) (hu : LocalSobolev Ω 2 u) (φ : 𝓓(Ω,ℝ)) :
    (∫ x, operator Ω g V u x * φ x ∂measure Ω g) =
      (∫ x, pair g x (gradient Ω u x) (differential φ x) + V x * u x * φ x ∂measure Ω g) := by
  have hs := hu.of_le (by decide : 1 ≤ 2)
  have he := hg.source_integrable (hg.laplace_local hu) φ
  have hp := hg.source_integrable (hu.potential_two hv) φ
  have hi := hg.pair_integrable hs φ
  simp only [operator,add_mul,neg_mul]
  have hn : Integrable (fun x => -(laplace Ω g u x * φ x)) (measure Ω g) := he.neg
  rw [integral_add hn hp,integral_neg,hg.parts hu,neg_neg,integral_add hi hp]

theorem Metric.scalar_weak (hv : LocalL2 Ω V) (hu : LocalSobolev Ω 2 u) (hf : LocalL2 Ω f) :
    WeakSolution Ω g V f u ↔ operator Ω g V u =ᵐ[measure Ω g] f := by
  have hv' : Green.LocalLp volume Ω (3/2) V :=
    Green.LocalLp.mono_exponent (show Green.LocalLp volume Ω 2 V from hv)
      ((ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr (by norm_num))
  have hs := hu.of_le (by decide : 1 ≤ 2)
  have hp := hg.operator_local hv hu
  constructor
  · intro h
    let d := fun x => density g x • (operator Ω g V u x - f x)
    have hd : LocallyIntegrableOn d (Ω : Set X) volume := by
      have hh : LocalL2 Ω (fun x => operator Ω g V u x - f x) :=
        fun K hk hc => (hp K hk hc).sub (hf K hk hc)
      exact (hh.smul_continuous hg.density_smooth.continuousOn).locallyIntegrable
    have hz : d =ᵐ[vol Ω] 0 := by
      apply test_separation hd
      intro φ
      have hh : (∫ x, operator Ω g V u x * φ x ∂measure Ω g) = ∫ x, f x * φ x ∂measure Ω g := by
        rw [hg.weak_pairing hv hu φ,integral_add (hg.pair_integrable hs φ) (hg.potential_integrable hv' hs φ)]
        exact h.split φ
      have hd' := sub_eq_zero.mpr hh
      rw [← integral_sub (hg.source_integrable hp φ) (hg.source_integrable hf φ),hg.integral] at hd'
      refine Eq.trans ?_ hd'
      apply setIntegral_congr_fun Ω.isOpen.measurableSet
      intro x _
      simp only [d,smul_eq_mul]
      ring
    apply hg.ae_iff.mpr
    filter_upwards [hz,ae_restrict_mem Ω.isOpen.measurableSet] with x hx hx'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (hg.one.density_pos hx').ne')
  · intro he
    refine ⟨hg,hv',hf,hs,fun φ => ?_⟩
    unfold integrand
    have hi : Integrable (fun x => pair g x (gradient Ω u x) (differential φ x) +
        V x * u x * φ x) (measure Ω g) :=
      (hg.pair_integrable hs φ).add (hg.potential_integrable hv' hs φ)
    rw [integral_sub hi (hg.source_integrable hf φ),
      ← hg.weak_pairing hv hu φ]
    exact sub_eq_zero.mpr (integral_congr_ae (he.mono fun _ hx => congrArg (· * _) hx))

end Curvature.Weighted.Geometric
