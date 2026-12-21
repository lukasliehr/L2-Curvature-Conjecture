import Curvature.Fourier.TimeSlices.ProductTests
import Mathlib.Topology.Compactness.Lindelof

/-!
# A common full-measure set for all real derivative tests

Instead of enumerating a dense set of tests, cover the complement
of the solution set in L² × L² by the open sets on which one test
fails. Second countability gives a countable subcover.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Fourier.TimeSlices
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Sobolev (HasWeakDeriv testD test_integral_eq)
open Fourier.ProductL2 (slice slice_mem coe_slice)
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {U : Opens A} {V : Opens B}

section Pairing
variable [MeasurableSpace A] {μ : Measure A} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {φ : A → ℝ}

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace E] in
theorem test_product (hφ : MemLp φ 2 μ) {u : A → E} (hu : MemLp u 2 μ) :
    Integrable (fun x => φ x • u x) μ :=
  memLp_one_iff_integrable.mp (hu.smul hφ)

def pairing (hφ : MemLp φ 2 μ) : Lp E 2 μ →L[ℝ] E :=
  let L : Lp E 2 μ →ₗ[ℝ] E :=
    { toFun := fun u => ∫ x, φ x • u x ∂μ
      map_add' := fun u v => by
        refine (integral_congr_ae ?_).trans
          (integral_add (test_product hφ (Lp.memLp u)) (test_product hφ (Lp.memLp v)))
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [hx,Pi.add_apply,smul_add]
      map_smul' := fun c u => by
        refine (integral_congr_ae ?_).trans (integral_smul c (fun x => φ x • u x))
        filter_upwards [Lp.coeFn_smul c u] with x hx
        rw [hx,Pi.smul_apply,smul_comm] }
  L.mkContinuous (eLpNorm φ 2 μ).toReal fun u => by
    have hh := enorm_integral_le_lintegral_enorm (μ := μ) (fun x => φ x • u x)
    rw [← eLpNorm_one_eq_lintegral_enorm] at hh
    have hb := hh.trans (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (Lp.memLp u).1 hφ.1)
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hφ.2.ne (Lp.memLp u).2.ne) hb
    rw [toReal_enorm,ENNReal.toReal_mul,← Lp.norm_def] at ht
    exact ht

end Pairing

variable [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A]
    {μ : Measure A} [μ.IsAddHaarMeasure] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {d : A}

def relation (μ : Measure A) (d : A) (f g : A → E) (φ : 𝓓(U,ℝ)) : Prop :=
  (∫ x in (U : Set A), φ x • g x ∂μ) = -(∫ x in (U : Set A), testD [d] φ x • f x ∂μ)

omit [CompleteSpace E] in
theorem relation_iff {f g : A → E} (hf : MemLp f 2 (μ.restrict U))
    (hg : MemLp g 2 (μ.restrict U)) :
    HasWeakDeriv μ U [d] f g ↔ ∀ φ : 𝓓(U,ℝ), relation μ d f g φ := by
  have he (φ : 𝓓(U,ℝ)) : relation μ d f g φ ↔ (∫ x, φ x • g x ∂μ) =
      ((-1:ℝ) ^ [d].length) • (∫ x, testD [d] φ x • f x ∂μ) := by
    simp only [relation,test_integral_eq,List.length_singleton,pow_one,neg_smul,one_smul]
  exact ⟨fun h φ => (he φ).mpr (h.equation φ),fun h =>
    ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num)),
      locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable (by norm_num)),
      fun φ => (he φ).mp (h φ)⟩⟩

omit [BorelSpace A] [FiniteDimensional ℝ A] [μ.IsAddHaarMeasure] [CompleteSpace E] in
theorem relation_congr {f f' g g' : A → E} (hf : f =ᵐ[μ.restrict U] f')
    (hg : g =ᵐ[μ.restrict U] g') (φ : 𝓓(U,ℝ)) :
    relation μ d f g φ ↔ relation μ d f' g' φ := by
  unfold relation
  rw [integral_congr_ae (hg.mono fun x hx => congrArg (φ x • ·) hx),
    integral_congr_ae (hf.mono fun x hx => congrArg (testD [d] φ x • ·) hx)]

omit [FiniteDimensional ℝ A] in
theorem test_mem (μ : Measure A) [μ.IsAddHaarMeasure] (φ : 𝓓(U,ℝ)) :
    MemLp φ 2 (μ.restrict U) :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

theorem countable_tests [SeparableSpace E] [SeparableSpace (Lp ℝ 2 (μ.restrict U))]
    (d : A) :
    ∃ φ : ℕ → 𝓓(U,ℝ), ∀ f g : A → E, MemLp f 2 (μ.restrict U) → MemLp g 2 (μ.restrict U) →
      (∀ j, relation μ d f g (φ j)) → HasWeakDeriv μ U [d] f g := by
  let L := Lp E 2 (μ.restrict U)
  letI : SeparableSpace L := Fourier.ProductL2.separable _ E
  let bad (φ : 𝓓(U,ℝ)) := {z : L × L | ¬ relation μ d z.1 z.2 φ}
  have ho (φ : 𝓓(U,ℝ)) : IsOpen (bad φ) := by
    have hc := (pairing (E := E) (test_mem μ φ)).continuous.comp
      (continuous_snd (X := L))
    have hd := (pairing (E := E) (test_mem μ (testD [d] φ))).continuous.comp
      (continuous_fst (Y := L))
    exact (isClosed_eq hc hd.neg).isOpen_compl
  obtain ⟨φ,hφ⟩ := eq_open_union_nat bad ho
  refine ⟨φ,fun f g hf hg h => (relation_iff hf hg).mpr fun ψ => ?_⟩
  let z : L × L := (hf.toLp _,hg.toLp _)
  have he (θ : 𝓓(U,ℝ)) : relation μ d f g θ ↔ relation μ d z.1 z.2 θ :=
    relation_congr hf.coeFn_toLp.symm hg.coeFn_toLp.symm θ
  by_contra hn
  have hz : z ∈ ⋃ ψ, bad ψ := mem_iUnion.mpr ⟨ψ,fun hu => hn ((he ψ).mpr hu)⟩
  rw [← hφ] at hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact hi ((he _).mp (h i))

end Curvature.Fourier.TimeSlices
