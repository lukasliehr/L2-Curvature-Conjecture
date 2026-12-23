import Curvature.Strichartz.Parametrix.Kernel

/-!
# The bounded frequency operator of a fixed-time estimate

Used in Lemma `st:strichartz-energy-bridge:L4`. An operator `V(t)` with an `L²` bound on a measure
of the slab defines a bounded linear map between the `L²` classes. Its composition with the
adjoint of another such map is the composition of the pointwise operators, so the dispersive bound
of the kernel is an essential supremum bound for the classes.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace Curvature.Strichartz.Energy

open Angular (Sphere)
open Restart.Completed.Annular (integrand phaseIntegral)
open Sobolev (Domain)

section Linear

variable {X : Type*} {u : X × Sphere → ℝ} {a : X × Sphere → ℂ} {κ : ℝ → ℂ} {F G : Domain 3 → ℂ}

theorem operator_congr (j : ℤ) (he : F =ᵐ[volume] G) :
    frequencyOperator u a κ j F = frequencyOperator u a κ j G :=
  phaseIntegral_congr (he.mono fun ξ hξ => by simp only [dilated,hξ])

theorem operator_add (hu : ∀ x, Continuous fun θ => u (x,θ)) (ha : ∀ x, Continuous fun θ => a (x,θ))
    (K : RadialCutoff κ) (j : ℤ) (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    frequencyOperator u a κ j (F+G) =
      frequencyOperator u a κ j F + frequencyOperator u a κ j G := by
  funext x
  refine Eq.trans (integral_congr_ae (.of_forall fun ξ => ?_)) (integral_add
    (integrand_integrable (hu x) (ha x) (K.dilated_integrable j hF))
    (integrand_integrable (hu x) (ha x) (K.dilated_integrable j hG)))
  simp only [integrand,dilated,Pi.add_apply]
  split_ifs <;> ring

theorem operator_smul (j : ℤ) (c : ℂ) :
    frequencyOperator u a κ j (c • F) = c • frequencyOperator u a κ j F := by
  funext x
  refine Eq.trans (integral_congr_ae (.of_forall fun ξ => ?_)) (integral_const_mul c _)
  simp only [integrand,dilated,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring

end Linear

variable {M : Type*} [TopologicalSpace M] [FirstCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {u : M × Sphere → ℝ} {a : M × Sphere → ℂ} {κ : ℝ → ℂ} {ν : Measure M}

omit [MeasurableSpace M] [BorelSpace M] in
theorem operator_continuous (hu : Continuous u) (ha : Continuous a) (K : RadialCutoff κ) (j : ℤ)
    {F : Domain 3 → ℂ} (hF : MemLp F 2 volume) : Continuous (frequencyOperator u a κ j F) :=
  frequencyOperator_continuous hu ha K.smooth.continuous K.compact K.positive j hF

/-- The bounded linear map of a fixed-time estimate. -/
theorem exists_operator (hu : Continuous u) (ha : Continuous a) (K : RadialCutoff κ) (j : ℤ)
    {C : ℝ≥0} (hC : ∀ F : Domain 3 → ℂ, MemLp F 2 volume →
      eLpNorm (frequencyOperator u a κ j F) 2 ν ≤ C * eLpNorm F 2 volume) :
    ∃ T : Lp ℂ 2 (volume : Measure (Domain 3)) →L[ℂ] Lp ℂ 2 ν,
      (∀ F, T F =ᵐ[ν] frequencyOperator u a κ j F) ∧ ∀ F, ‖T F‖ ≤ C * ‖F‖ := by
  have hm (F : Lp ℂ 2 (volume : Measure (Domain 3))) :
      MemLp (frequencyOperator u a κ j F) 2 ν :=
    ⟨(operator_continuous hu ha K j (Lp.memLp F)).measurable.aestronglyMeasurable,
      (hC F (Lp.memLp F)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top F))⟩
  have hu' (x : M) : Continuous fun θ => u (x,θ) := hu.comp (Continuous.prodMk_right x)
  have ha' (x : M) : Continuous fun θ => a (x,θ) := ha.comp (Continuous.prodMk_right x)
  let T : Lp ℂ 2 (volume : Measure (Domain 3)) →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun F := (hm F).toLp _
      map_add' F G := by
        rw [← MemLp.toLp_add]
        refine (MemLp.toLp_eq_toLp_iff _ _).mpr (.of_forall fun x => ?_)
        rw [operator_congr j (Lp.coeFn_add F G),operator_add hu' ha' K j (Lp.memLp F) (Lp.memLp G)]
      map_smul' c F := by
        rw [RingHom.id_apply,← MemLp.toLp_const_smul]
        refine (MemLp.toLp_eq_toLp_iff _ _).mpr (.of_forall fun x => ?_)
        rw [operator_congr j (Lp.coeFn_smul c F),operator_smul] }
  have hb (F : Lp ℂ 2 (volume : Measure (Domain 3))) : ‖T F‖ ≤ C * ‖F‖ := by
    have h := hC F (Lp.memLp F)
    have he : ‖T F‖ₑ = eLpNorm (frequencyOperator u a κ j F) 2 ν := Lp.enorm_toLp (hm F)
    rw [← he,← Lp.enorm_def,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  exact ⟨T.mkContinuous C hb,fun F => (hm F).coeFn_toLp,hb⟩

theorem essential_bound {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {f f' : Z → ℂ} {C : ℝ}
    (he : f =ᵐ[ν] f') (hb : ∀ᵐ x ∂ν, ‖f' x‖ ≤ C) : eLpNorm f ⊤ ν ≤ ENNReal.ofReal C := by
  rw [eLpNorm_congr_ae he,eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound hb

theorem integrable_norm {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {f : Z → ℂ}
    (hi : Integrable f ν) : eLpNorm f 1 ν = ENNReal.ofReal (∫ y, ‖f y‖ ∂ν) := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  exact (ofReal_integral_norm_eq_lintegral_enorm hi).symm

variable {ν' : Measure M} {A : ℝ}

omit [FirstCountableTopology M] in
/-- The dispersive bound of the composed classes. -/
theorem operator_dispersion [SFinite ν'] (hu : Continuous u) (ha : Continuous a)
    (hA : ∀ w, ‖a w‖ ≤ A) (K : RadialCutoff κ) {t : M → ℝ} {CD : ℝ≥0} (hD : Inputs.Disp t u CD)
    (j : ℕ) {r s : ℝ} (hν : ∀ᵐ y ∂ν, t y = r) (hν' : ∀ᵐ y ∂ν', t y = s) (hne : r ≠ s)
    {T : Lp ℂ 2 (volume : Measure (Domain 3)) →L[ℂ] Lp ℂ 2 ν}
    {T' : Lp ℂ 2 (volume : Measure (Domain 3)) →L[ℂ] Lp ℂ 2 ν'}
    (hT : ∀ F, T F =ᵐ[ν] frequencyOperator u a κ j F)
    (hT' : ∀ F, T' F =ᵐ[ν'] frequencyOperator u a κ j F)
    (F : Lp ℂ 2 ν') (hF : MemLp F 1 ν') :
    MemLp (T (ContinuousLinearMap.adjoint T' F)) ⊤ ν ∧
      eLpNorm (T (ContinuousLinearMap.adjoint T' F)) ⊤ ν ≤ ENNReal.ofReal
        (2 * radialSize κ * CD * A ^ 2 * 2 ^ (2 * j) * |r-s|⁻¹) * eLpNorm F 1 ν' := by
  have hi : Integrable F ν' := memLp_one_iff_integrable.mp hF
  have hq : ContinuousLinearMap.adjoint T' F =
      (adjoint_memLp j hu ha hi hA K).toLp (adjointOperator ν' u a κ j F) := by
    rw [← adjoint_eq j hu ha hi hA K T' hT' (Lp.memLp F),Lp.toLp_coeFn]
  have he : T (ContinuousLinearMap.adjoint T' F) =ᵐ[ν]
      frequencyOperator u a κ j (adjointOperator ν' u a κ j F) := by
    refine (hT _).trans (.of_forall fun x => ?_)
    rw [hq,operator_congr j (adjoint_memLp j hu ha hi hA K).coeFn_toLp]
  have hb : eLpNorm (T (ContinuousLinearMap.adjoint T' F)) ⊤ ν ≤ ENNReal.ofReal
      (2 * radialSize κ * CD * A ^ 2 * 2 ^ (2 * j) * |r-s|⁻¹) * eLpNorm F 1 ν' := by
    have hc : 0 ≤ 2 * radialSize κ * CD * A ^ 2 * 2 ^ (2 * j) * |r-s|⁻¹ := by
      have := RadialCutoff.size_nonneg (κ := κ)
      positivity
    rw [integrable_norm hi]
    refine (essential_bound he ?_).trans_eq (ENNReal.ofReal_mul hc)
    filter_upwards [hν] with x hx
    have h := dispersive_bound hu ha hA K hD j hν' hi (x := x) (hx ▸ hne)
    rwa [hx,div_eq_mul_inv] at h
  exact ⟨⟨Lp.aestronglyMeasurable _,hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    hF.eLpNorm_lt_top)⟩,hb⟩

end Curvature.Strichartz.Energy
