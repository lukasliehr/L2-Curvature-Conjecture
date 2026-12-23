import Curvature.Strichartz.Abstract.Estimate
import Curvature.Strichartz.Parametrix.Energy.Operator
import Curvature.Strichartz.Parametrix.Energy.Slab

/-!
# The spacetime `L⁴` bound of a frequency operator

Lemma `st:strichartz-energy-bridge:L4`. The fixed-time estimate is the energy input and the
dispersive bound of the composition kernel is the second input of the abstract `TT*` theorem,
applied on the slab with the image measures of the leaves. The joint realization of `V(t)h` is the
continuous function `Vh` itself. The lapse bound compares the two spacetime norms.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology

noncomputable section

namespace Curvature.Strichartz.Energy

open Angular (Sphere)
open Harmonic (X)
open Sobolev (Domain)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4

/-- The coefficient of the `L⁴` bound for the measure `dt dμ_t`. -/
def fourthCoefficient (CD Ca : ℝ≥0) (κ : ℝ → ℂ) (A : ℝ) (j : ℕ) : ℝ :=
  Abstract.strichartzConstant * (2 * radialSize κ * CD) ^ (1/4 : ℝ) * (Ca:ℝ) ^ (1/2 : ℝ) *
    A ^ (1/2 : ℝ) * 2 ^ ((j:ℝ)/2)

theorem fourthCoefficient_nonneg (CD Ca : ℝ≥0) (κ : ℝ → ℂ) {A : ℝ} (hA : 0 ≤ A) (j : ℕ) :
    0 ≤ fourthCoefficient CD Ca κ A j := by
  have h₁ := Abstract.strichartzConstant_pos
  have h₂ := RadialCutoff.size_nonneg (κ := κ)
  have h₃ := CD.coe_nonneg
  have h₄ := Ca.coe_nonneg
  unfold fourthCoefficient
  positivity

/-- The abstract coefficient with the dispersive constant `2 c_κ C_D ‖a‖² 2^{2j}`. -/
theorem coefficient_eq (CD Ca : ℝ≥0) (κ : ℝ → ℂ) {A : ℝ} (hA : 0 ≤ A) (j : ℕ) :
    Abstract.strichartzConstant * (Ca:ℝ) ^ (1/2 : ℝ) *
      (2 * radialSize κ * CD * A ^ 2 * 2 ^ (2 * j)) ^ (1/4 : ℝ) =
        fourthCoefficient CD Ca κ A j := by
  have h₂ := RadialCutoff.size_nonneg (κ := κ)
  have h₃ := CD.coe_nonneg
  have h₅ : (A ^ 2) ^ (1/4 : ℝ) = A ^ (1/2 : ℝ) := by
    rw [← Real.rpow_natCast A 2,← Real.rpow_mul hA]
    norm_num
  have h₆ : ((2:ℝ) ^ (2 * j)) ^ (1/4 : ℝ) = 2 ^ ((j:ℝ)/2) := by
    rw [← Real.rpow_natCast 2 (2 * j),← Real.rpow_mul zero_le_two]
    congr 1
    push_cast
    ring
  rw [fourthCoefficient,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),h₅,h₆]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField (𝓡∂ 4) M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation (𝓡∂ 4) g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (h : Atoms.FramedSlab g J t a b o)
    {σ : ℝ} {u : M × Sphere → ℝ}

attribute [local instance] Atoms.FramedSlab.countable

theorem leafNorm_image {G : M → ℂ} (hG : Continuous G) (p : ℝ≥0∞) (s : J) :
    eLpNorm G p (leafImage h s) = leafNorm h p s G :=
  eLpNorm_map_measure hG.measurable.aestronglyMeasurable
    measurable_subtype_coe.aemeasurable

include h in
/-- The `L⁴` bounds of `Vh` for `dt dμ_t` and for the spacetime volume. -/
theorem fourth_bound (U : Phase A₄ g t σ u) {CD : ℝ≥0} (hD : Inputs.Disp t u CD)
    {c : M × Sphere → ℂ} (hc : Continuous c) (hs : supNorm c < ⊤) {κ : ℝ → ℂ}
    (K : RadialCutoff κ) (j : ℕ) {Ca : ℝ≥0}
    (hE : ∀ (s : J) (F : Domain 3 → ℂ), MemLp F 2 volume →
      leafNorm h 2 s (frequencyOperator u c κ j F) ≤ Ca * spectralNorm F)
    {F : Domain 3 → ℂ} (hF : MemLp F 2 volume) :
    Continuous (frequencyOperator u c κ j F) ∧
      mixedNorm h 4 4 (frequencyOperator u c κ j F) ≤
        ENNReal.ofReal (fourthCoefficient CD Ca κ (supNorm c).toReal j) * spectralNorm F ∧
      spaceNorm h 4 (frequencyOperator u c κ j F) ≤
        ENNReal.ofReal ((3/2) ^ (1/4 : ℝ) *
          fourthCoefficient CD Ca κ (supNorm c).toReal j) * spectralNorm F := by
  have hu : Continuous u := U.smooth.mdifferentiable.continuous
  have hA : ∀ w, ‖c w‖ ≤ (supNorm c).toReal := (supNorm_le_iff ENNReal.toReal_nonneg).mp
    (ENNReal.ofReal_toReal hs.ne).ge
  have hA₀ : 0 ≤ (supNorm c).toReal := ENNReal.toReal_nonneg
  have hcont {G : Domain 3 → ℂ} (hG : MemLp G 2 volume) :
      Continuous (frequencyOperator u c κ j G) := operator_continuous hu hc K j hG
  have hE' (s : J) (G : Domain 3 → ℂ) (hG : MemLp G 2 volume) :
      eLpNorm (frequencyOperator u c κ j G) 2 (leafImage h s) ≤ Ca * eLpNorm G 2 volume := by
    rw [leafNorm_image h (hcont hG)]
    exact hE s G hG
  choose V hV hV' using fun s : J => exists_operator hu hc K j (hE' s)
  have hr (G : Lp ℂ 2 (volume : Measure (Domain 3))) :
      Abstract.Realizes V G fun z => frequencyOperator u c κ j G z.2 :=
    ⟨(hcont (Lp.memLp G)).measurable.comp measurable_snd,fun s => (hV s G).symm⟩
  have S : Abstract.Setting J.carrier (leafImage h) (clockMeasure h) V :=
    ⟨slab_slices h,fun G => ⟨_,hr G⟩⟩
  have B : Abstract.TwoInputs V Ca
      (2 * radialSize κ * CD * (supNorm c).toReal ^ 2 * 2 ^ (2 * j)) :=
    { energy_nonneg := Ca.coe_nonneg
      dispersion_nonneg := by
        have := RadialCutoff.size_nonneg (κ := κ)
        positivity
      energy := hV'
      dispersion := fun r s hne f hf => by
        haveI : SigmaFinite (leafImage h s) := (leafImage_properties h s).1
        exact operator_dispersion hu hc hA K hD j (leafImage_properties h r).2.1
          (leafImage_properties h s).2.1 (fun he => hne (Subtype.ext he.symm)) (hV r) (hV s) f hf }
  have hb := (Abstract.ttstar S B (hr (hF.toLp F))).2.2.2.1
  have hq : frequencyOperator u c κ j (hF.toLp F) = frequencyOperator u c κ j F :=
    operator_congr j hF.coeFn_toLp
  have hn : ENNReal.ofReal ‖hF.toLp F‖ = spectralNorm F := by
    rw [ofReal_norm,Lp.enorm_toLp]
    rfl
  have hc₀ := fourthCoefficient_nonneg CD Ca κ hA₀ j
  rw [hq,coefficient_eq CD Ca κ hA₀ j,ENNReal.ofReal_mul hc₀,hn] at hb
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := (ENNReal.ofReal_ofNat 4).symm
  refine ⟨hcont hF,?_,?_⟩
  · rw [h4,mixedNorm_eq h (hcont hF) (by norm_num),← h4]
    exact hb
  · have h₁ := spaceNorm_le h (hcont hF) (p := 4) four_pos
    rw [← h4] at h₁
    refine h₁.trans ((mul_le_mul_right hb _).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity),mul_assoc]

end Curvature.Strichartz.Energy
