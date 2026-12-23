import Curvature.Analysis.Elementary.Norms

/-!
# Products, restriction and domination of Lebesgue classes

Lemmas `st:xb-040:lp-estimates` and `st:fe040-2:class-bounds`. All statements hold for an
arbitrary measure. The norm of a class is the real value of the extended seminorm of any
representative, and the reciprocal of the infinite exponent is zero in both conventions used
below, `∞⁻¹ = 0` for extended numbers and `1 / (∞).toReal = 0` for real ones.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Connection.Temporal

variable {α E F G : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {p₁ p₂ p r : ℝ≥0∞}

/-- **Lemma `st:xb-040:lp-estimates`(a).** A continuous operation B with `|B(v,w)| ≤ |v||w|` acts on
classes. The product class does not depend on the representatives. -/
theorem holder_operation (h : p₁⁻¹ + p₂⁻¹ = p⁻¹) {B : E → F → G}
    (hB : Continuous fun z : E × F => B z.1 z.2) (hb : ∀ v w, ‖B v w‖ ≤ ‖v‖ * ‖w‖)
    (u : Lp E p₁ μ) (v : Lp F p₂ μ) :
    ∃ w : Lp G p μ, (∀ (u' : α → E) (v' : α → F), u' =ᵐ[μ] u → v' =ᵐ[μ] v →
        MemLp (fun x => B (u' x) (v' x)) p μ ∧ w =ᵐ[μ] fun x => B (u' x) (v' x)) ∧
      ‖w‖ ≤ ‖u‖ * ‖v‖ := by
  obtain ⟨hm,hn⟩ := FiniteBochner.bochner_holder hB h (Lp.memLp u) (Lp.memLp v)
    (.of_forall fun x => hb _ _)
  refine ⟨hm.toLp _,fun u' v' hu hv => ?_,?_⟩
  · have he : (fun x => B (u x) (v x)) =ᵐ[μ] fun x => B (u' x) (v' x) := by
      filter_upwards [hu,hv] with x h₁ h₂
      rw [h₁,h₂]
    exact ⟨hm.ae_eq he,hm.coeFn_toLp.trans he⟩
  · rwa [Lp.norm_toLp,Lp.norm_def,Lp.norm_def]

/-- The same bound for representatives. -/
theorem holder_bound (h : p₁⁻¹ + p₂⁻¹ = p⁻¹) {B : E → F → G} (hb : ∀ v w, ‖B v w‖ ≤ ‖v‖ * ‖w‖)
    {u : α → E} {v : α → F} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x => B (u x) (v x)) p μ ≤ eLpNorm u p₁ μ * eLpNorm v p₂ μ := by
  haveI : ENNReal.HolderTriple p₁ p₂ p := ⟨h⟩
  simpa only [ENNReal.ofReal_one,one_mul] using eLpNorm_le_mul_of_ae_le_mul (r := p) hu hv
    zero_le_one (h := fun x => B (u x) (v x)) (.of_forall fun x => by
      rw [one_mul]
      exact hb _ _)

/-- **Lemma `st:xb-040:lp-estimates`(b).** On a set K of finite measure a function in `Lʳ(K)`
belongs to `Lᵖ(K)` for `p ≤ r`, with the power `1/p - 1/r` of the measure as factor. Both norms
vanish on a null set. -/
theorem finite_comparison {K : Set α} (hK : μ K < ⊤) (h : p ≤ r) {u : α → E}
    (hu : MemLp u r (μ.restrict K)) :
    ∃ hp : MemLp u p (μ.restrict K),
      (0 < μ.real K →
        ‖hp.toLp u‖ ≤ μ.real K ^ (1 / p.toReal - 1 / r.toReal) * ‖hu.toLp u‖) ∧
      (μ.real K = 0 → ‖hp.toLp u‖ = 0 ∧ ‖hu.toLp u‖ = 0) := by
  haveI : IsFiniteMeasure (μ.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hp := hu.mono_exponent h
  refine ⟨hp,fun h₀ => ?_,fun h₀ => ?_⟩
  · have hk : μ K ≠ 0 := fun hk => h₀.ne' (by rw [measureReal_def,hk,ENNReal.toReal_zero])
    have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h hu.1
    rw [Measure.restrict_apply_univ] at hb
    have hc : μ K ^ (1 / p.toReal - 1 / r.toReal) ≠ ⊤ := by
      rw [Ne,ENNReal.rpow_eq_top_iff]
      rintro (⟨h₁,_⟩ | ⟨h₁,_⟩)
      · exact hk h₁
      · exact hK.ne h₁
    have hb' := ENNReal.toReal_mono (ENNReal.mul_ne_top hu.2.ne hc) hb
    rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,mul_comm] at hb'
    rwa [Lp.norm_toLp,Lp.norm_toLp,measureReal_def]
  · have hk : μ.restrict K = 0 := by
      rw [Measure.restrict_eq_zero]
      exact (measureReal_eq_zero_iff hK.ne).mp h₀
    rw [Lp.norm_toLp,Lp.norm_toLp,hk,eLpNorm_measure_zero,eLpNorm_measure_zero]
    exact ⟨ENNReal.toReal_zero,ENNReal.toReal_zero⟩

/-- Borel maps into a finite-dimensional space are strongly measurable. -/
theorem borel_strongly [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : α → E} (hu : Measurable u) : StronglyMeasurable u := by
  haveI := FiniteDimensional.proper_real E
  exact hu.stronglyMeasurable

/-- **Lemma `st:fe040-2:class-bounds`(1).** Domination of the lengths. -/
theorem class_domination {u : α → E} {v : α → F} (hu : AEStronglyMeasurable u μ)
    (hv : MemLp v p μ) (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖v x‖) :
    ∃ hu' : MemLp u p μ, ‖hu'.toLp u‖ ≤ ‖hv.toLp v‖ := by
  refine ⟨hv.of_le hu h,?_⟩
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact ENNReal.toReal_mono hv.2.ne (eLpNorm_mono_ae h)

/-- **Lemma `st:fe040-2:class-bounds`(2).** The restriction of a class to a subset K. -/
theorem class_restriction (K : Set α) (u : Lp E p μ) :
    ∃ w : Lp E p (μ.restrict K), (∀ u' : α → E, u' =ᵐ[μ] u → w =ᵐ[μ.restrict K] u') ∧
      ‖w‖ ≤ ‖u‖ := by
  have hm := (Lp.memLp u).restrict K
  refine ⟨hm.toLp _,fun u' hu => ?_,?_⟩
  · exact hm.coeFn_toLp.trans (show u' =ᵐ[μ.restrict K] u from ae_restrict_of_ae hu).symm
  rw [Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp u).2.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- **Lemma `st:fe040-2:class-bounds`(3).** The essential bound of a class in `L^∞`. -/
theorem class_essential {u : α → E} (hu : MemLp u ⊤ μ) : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖hu.toLp u‖ := by
  rw [Lp.norm_toLp,eLpNorm_exponent_top]
  have hf : eLpNormEssSup u μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]
    exact hu.2.ne
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := μ)] with x hx
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono hf hx

/-- **Lemma `st:fe040-2:class-bounds`(3), converse.** A finite bound gives membership. -/
theorem class_of_essential {u : α → E} (hu : AEStronglyMeasurable u μ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ A) : ∃ hu' : MemLp u ⊤ μ, ‖hu'.toLp u‖ ≤ A := by
  have hb : eLpNorm u ⊤ μ ≤ ENNReal.ofReal A := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound h
  refine ⟨⟨hu,hb.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hA hb

end Curvature.Connection.Temporal
