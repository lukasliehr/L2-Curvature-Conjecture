import Curvature.Aggregation.AssembledError.Completion
import Curvature.Aggregation.AssembledError.CovectorSpace

/-!
# The extensions of the errors to the weighted completions

For `st:zp-s147:errors`. An error record extends the operators `R_{1,σ}` and `R_{2,σ}` on every
birth cut uniquely to continuous linear operators on the completions of `𝒟` for `‖λf‖₂` and
`‖λ²f‖₂`. The inequalities of the record, also those for signed sums, hold for the extensions.
Restriction to a later cut commutes with the extension. For a class with both norms finite the
two scalar outputs agree.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (Space)
open Optical.AngularGeometry
open Optical.NormalData (Event Sign)
open ProductSlab.Impulse (sum_sign)
open Sobolev (Domain)
open Strichartz (Annular radialPower spectralNorm)

/-- The output space at weight two, with the sum of the two `L²(dV)` norms. -/
abbrev PairSpace {S : ℝ} (P : PhaseProduct S) (s : ℝ) : Type :=
  WithLp 1 (Lp ℂ 2 (P.cut s) × CovectorL2 P.slab s S)

/-- Limits in `L²` for two measures `ν ≤ μ` agree when the sequences agree. -/
theorem limit_ae {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ ν : Measure α}
    (hν : ν ≤ μ) {x : ℕ → Lp F 2 μ} {y : ℕ → Lp F 2 ν} {X : Lp F 2 μ} {Y : Lp F 2 ν}
    (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y)) (he : ∀ j, y j =ᵐ[ν] x j) :
    Y =ᵐ[ν] X := by
  have hX : MemLp X 2 ν := (Lp.memLp X).mono_measure hν
  have h₁ : Tendsto (fun j => (((Lp.memLp (x j)).mono_measure hν).toLp _ : Lp F 2 ν)) atTop
      (𝓝 (hX.toLp _)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hx) (fun _ => bot_le) fun j => ?_
    exact eLpNorm_mono_measure _ hν
  have h₂ : (fun j => (((Lp.memLp (x j)).mono_measure hν).toLp _ : Lp F 2 ν)) = y :=
    funext fun j => Lp.ext (((Lp.memLp (x j)).mono_measure hν).coeFn_toLp.trans (he j).symm)
  rw [h₂] at h₁
  rw [tendsto_nhds_unique hy h₁]
  exact hX.coeFn_toLp

/-- The signed Cauchy–Schwarz inequality for real numbers. -/
theorem signed_square_real (a : Sign → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ σ, c * a σ ≤ √2 * c * √(∑ σ, a σ ^ 2) := by
  have h : ∑ σ, a σ ≤ √2 * √(∑ σ, a σ ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sum_sign,sum_sign]
    nlinarith [sq_nonneg (a ⟨1,Or.inr rfl⟩ - a ⟨-1,Or.inl rfl⟩)]
  rw [← Finset.mul_sum,mul_comm √2 c,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hc

namespace ErrorRecord

variable {S : ℝ} {P : PhaseProduct S} {K η : ℝ} (h : ErrorRecord P K η) {s s' : ℝ}
    (hs : s ∈ Icc 0 S) (hs' : s' ∈ Icc 0 S) (σ : Sign) {f : Domain 3 → ℂ}
include h

theorem coefficient_nonneg : 0 ≤ K * η := mul_nonneg (zero_le_one.trans h.one_le) h.pos.le

omit h in
theorem spectral_finite (hf : Annular f) (i : ℕ) : spectralNorm (radialPower i f) < ⊤ := by
  rw [← weighted_norm]
  exact (annular_weighted hf i).2

include hs in
theorem error_memLp (hf : Annular f) : MemLp (P.error σ f) 2 (P.cut s) :=
  ⟨P.error_measurable hf s,(h.first s hs σ f hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (spectral_finite hf 1))⟩

include hs in
theorem errorDiff_finite (hf : Annular f) : covectorNorm P.slab s S (P.errorDiff σ f) < ⊤ :=
  (le_add_self.trans (h.second s hs σ f hf)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (spectral_finite hf 2))

omit h in
theorem errorDiff_measurable (hf : Annular f) :
    AEStronglyMeasurable (P.errorDiff σ f) (P.cut s) :=
  measurable_cut P.slab (P.errorDiff_continuous hf)

/-- The error on `𝒟` with values in `L²(dV)` of the cut. -/
def scalarCore : annularData →ₗ[ℂ] Lp ℂ 2 (P.cut s) where
  toFun f := (h.error_memLp hs σ (annularData_rep f)).toLp _
  map_add' f g := by
    refine Lp.ext ?_
    have hf := annularData_rep f
    have hg := annularData_rep g
    have hc : ((f + g : annularData).val : Domain 3 → ℂ) =ᵐ[volume] fun ξ =>
        1 * (f.val : Domain 3 → ℂ) ξ + 1 * (g.val : Domain 3 → ℂ) ξ := by
      filter_upwards [Lp.coeFn_add f.val g.val] with ξ hξ
      rw [one_mul,one_mul]
      exact hξ
    filter_upwards [(h.error_memLp hs σ (annularData_rep (f + g))).coeFn_toLp,
      (h.error_memLp hs σ hf).coeFn_toLp,(h.error_memLp hs σ hg).coeFn_toLp,
      Lp.coeFn_add ((h.error_memLp hs σ hf).toLp _) ((h.error_memLp hs σ hg).toLp _),
      cutVolume_mem P.slab] with p h₁ h₂ h₃ h₄ hp
    rw [h₁,h₄,Pi.add_apply,h₂,h₃,(P.outputs_congr hc).1,(P.outputs_combine hf hg 1 1 hp).1,
      one_mul,one_mul]
  map_smul' c f := by
    refine Lp.ext ?_
    have hf := annularData_rep f
    have hc : ((c • f : annularData).val : Domain 3 → ℂ) =ᵐ[volume] fun ξ =>
        c * (f.val : Domain 3 → ℂ) ξ + 0 * (f.val : Domain 3 → ℂ) ξ := by
      filter_upwards [Lp.coeFn_smul c f.val] with ξ hξ
      rw [zero_mul,add_zero]
      exact hξ
    filter_upwards [(h.error_memLp hs σ (annularData_rep (c • f))).coeFn_toLp,
      (h.error_memLp hs σ hf).coeFn_toLp,Lp.coeFn_smul c ((h.error_memLp hs σ hf).toLp _),
      cutVolume_mem P.slab] with p h₁ h₂ h₃ hp
    rw [h₁,RingHom.id_apply,h₃,Pi.smul_apply,h₂,(P.outputs_congr hc).1,
      (P.outputs_combine hf hf c 0 hp).1,zero_mul,add_zero,smul_eq_mul]

theorem scalarCore_ae (f : annularData) :
    h.scalarCore hs σ f =ᵐ[P.cut s] P.error σ (f.val : Domain 3 → ℂ) :=
  (h.error_memLp hs σ (annularData_rep f)).coeFn_toLp

/-- The differential of the error on `𝒟` with values in `L²(dV)` of the cut. -/
def covectorCore : annularData →ₗ[ℂ] CovectorL2 P.slab s S where
  toFun f := CovectorL2.mk _ (errorDiff_measurable σ (annularData_rep f))
    (h.errorDiff_finite hs σ (annularData_rep f))
  map_add' f g := by
    refine CovectorL2.ext ?_
    have hf := annularData_rep f
    have hg := annularData_rep g
    have hc : ((f + g : annularData).val : Domain 3 → ℂ) =ᵐ[volume] fun ξ =>
        1 * (f.val : Domain 3 → ℂ) ξ + 1 * (g.val : Domain 3 → ℂ) ξ := by
      filter_upwards [Lp.coeFn_add f.val g.val] with ξ hξ
      rw [one_mul,one_mul]
      exact hξ
    filter_upwards [CovectorL2.field_mk _ (errorDiff_measurable (P := P) (s := s) σ
        (annularData_rep (f + g))) (h.errorDiff_finite hs σ (annularData_rep (f + g))),
      CovectorL2.field_mk _ (errorDiff_measurable (P := P) (s := s) σ hf)
        (h.errorDiff_finite hs σ hf),
      CovectorL2.field_mk _ (errorDiff_measurable (P := P) (s := s) σ hg)
        (h.errorDiff_finite hs σ hg),
      CovectorL2.field_add (CovectorL2.mk _ (errorDiff_measurable (P := P) (s := s) σ hf)
        (h.errorDiff_finite hs σ hf)) (CovectorL2.mk _ (errorDiff_measurable (P := P) (s := s) σ hg)
        (h.errorDiff_finite hs σ hg)),cutVolume_mem P.slab] with p h₁ h₂ h₃ h₄ hp
    rw [h₁,h₄,h₂,h₃,(P.outputs_congr hc).2,(P.outputs_combine hf hg 1 1 hp).2,one_smul,one_smul]
  map_smul' c f := by
    refine CovectorL2.ext ?_
    have hf := annularData_rep f
    have hc : ((c • f : annularData).val : Domain 3 → ℂ) =ᵐ[volume] fun ξ =>
        c * (f.val : Domain 3 → ℂ) ξ + 0 * (f.val : Domain 3 → ℂ) ξ := by
      filter_upwards [Lp.coeFn_smul c f.val] with ξ hξ
      rw [zero_mul,add_zero]
      exact hξ
    filter_upwards [CovectorL2.field_mk _ (errorDiff_measurable (P := P) (s := s) σ
        (annularData_rep (c • f))) (h.errorDiff_finite hs σ (annularData_rep (c • f))),
      CovectorL2.field_mk _ (errorDiff_measurable (P := P) (s := s) σ hf)
        (h.errorDiff_finite hs σ hf),
      CovectorL2.field_smul c (CovectorL2.mk _ (errorDiff_measurable (P := P) (s := s) σ hf)
        (h.errorDiff_finite hs σ hf)),cutVolume_mem P.slab] with p h₁ h₂ h₃ hp
    have h₀ : (0:ℂ) • P.errorDiff σ (f.val : Domain 3 → ℂ) p = 0 :=
      ContinuousLinearMap.ext fun _ => zero_mul _
    rw [h₁,RingHom.id_apply,h₃,h₂,(P.outputs_congr hc).2,(P.outputs_combine hf hf c 0 hp).2,h₀,
      add_zero]

theorem covectorCore_ae (f : annularData) :
    (h.covectorCore hs σ f).field =ᵐ[P.cut s] P.errorDiff σ (f.val : Domain 3 → ℂ) :=
  CovectorL2.field_mk _ (errorDiff_measurable σ (annularData_rep f))
    (h.errorDiff_finite hs σ (annularData_rep f))

/-- The pair `(R_σ f,d R_σ f)` on `𝒟`. -/
def pairCore : annularData →ₗ[ℂ] PairSpace P s :=
  (WithLp.linearEquiv 1 ℂ _).symm.toLinearMap.comp
    ((h.scalarCore hs σ).prod (h.covectorCore hs σ))

theorem pairCore_apply (f : annularData) : (h.pairCore hs σ f).fst = h.scalarCore hs σ f ∧
    (h.pairCore hs σ f).snd = h.covectorCore hs σ f := ⟨rfl,rfl⟩

/-- The record at weight one, for the norms of the spaces. -/
theorem scalarCore_le (f : annularData) : ‖h.scalarCore hs σ f‖ ≤ K * η * ‖core 1 f‖ := by
  refine (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg h.coefficient_nonneg (norm_nonneg _))).mp ?_
  rw [ENNReal.ofReal_mul h.coefficient_nonneg,core_norm,Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),eLpNorm_congr_ae (h.scalarCore_ae hs σ f)]
  exact h.first s hs σ _ (annularData_rep f)

/-- The record at weight two, for the norms of the spaces. -/
theorem pairCore_le (f : annularData) : ‖h.pairCore hs σ f‖ ≤ K * η * ‖core 2 f‖ := by
  refine (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg h.coefficient_nonneg (norm_nonneg _))).mp ?_
  rw [ENNReal.ofReal_mul h.coefficient_nonneg,core_norm,WithLp.prod_norm_eq_of_L1,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),(h.pairCore_apply hs σ f).1,
    (h.pairCore_apply hs σ f).2,CovectorL2.enorm_eq,Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),eLpNorm_congr_ae (h.scalarCore_ae hs σ f),
    covectorNorm_congr P.slab (h.covectorCore_ae hs σ f)]
  exact h.second s hs σ _ (annularData_rep f)

/-- The continuous extension of `R_{1,σ}` to the completion at weight one. -/
def extendOne : Completed 1 →L[ℂ] Lp ℂ 2 (P.cut s) := (h.scalarCore hs σ).extendOfNorm (core 1)

/-- The continuous extension of `R_{2,σ}` to the completion at weight two. -/
def extendTwo : Completed 2 →L[ℂ] PairSpace P s := (h.pairCore hs σ).extendOfNorm (core 2)

theorem extendOne_core (f : annularData) : h.extendOne hs σ (core 1 f) = h.scalarCore hs σ f :=
  LinearMap.extendOfNorm_eq (core_dense 1) ⟨_,h.scalarCore_le hs σ⟩ f

theorem extendTwo_core (f : annularData) : h.extendTwo hs σ (core 2 f) = h.pairCore hs σ f :=
  LinearMap.extendOfNorm_eq (core_dense 2) ⟨_,h.pairCore_le hs σ⟩ f

/-- The extensions are the only continuous maps with the given values on `𝒟`. -/
theorem extend_unique :
    (∀ T : Completed 1 → Lp ℂ 2 (P.cut s), Continuous T →
      (∀ f, T (core 1 f) = h.scalarCore hs σ f) → T = h.extendOne hs σ) ∧
    ∀ T : Completed 2 → PairSpace P s, Continuous T →
      (∀ f, T (core 2 f) = h.pairCore hs σ f) → T = h.extendTwo hs σ :=
  ⟨fun _ hT he => (core_dense 1).equalizer hT (h.extendOne hs σ).continuous
      (funext fun f => (he f).trans (h.extendOne_core hs σ f).symm),
    fun _ hT he => (core_dense 2).equalizer hT (h.extendTwo hs σ).continuous
      (funext fun f => (he f).trans (h.extendTwo_core hs σ f).symm)⟩

/-- The inequalities for single data pass to the completions. -/
theorem extend_le : (∀ x, ‖h.extendOne hs σ x‖ ≤ K * η * ‖x‖) ∧
    ∀ x, ‖h.extendTwo hs σ x‖ ≤ K * η * ‖x‖ :=
  ⟨LinearMap.norm_extendOfNorm_apply_le (core_dense 1) _ (h.scalarCore_le hs σ),
    LinearMap.norm_extendOfNorm_apply_le (core_dense 2) _ (h.pairCore_le hs σ)⟩

/-- The inequalities for signed sums pass to the completions. -/
theorem extend_sum_le :
    (∀ x : Sign → Completed 1, ‖∑ σ, h.extendOne hs σ (x σ)‖ ≤
      √2 * (K * η) * √(∑ σ, ‖x σ‖ ^ 2)) ∧
    ∀ x : Sign → Completed 2, ‖∑ σ, h.extendTwo hs σ (x σ)‖ ≤
      √2 * (K * η) * √(∑ σ, ‖x σ‖ ^ 2) :=
  ⟨fun _ => (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ => (h.extend_le hs σ).1 _).trans
      (signed_square_real _ h.coefficient_nonneg)),
    fun _ => (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ => (h.extend_le hs σ).2 _).trans
      (signed_square_real _ h.coefficient_nonneg))⟩

/-- On the intersection of the completions the two scalar outputs agree. -/
theorem extend_agree (x : Completed 1) (y : Completed 2)
    (he : (x : Domain 3 → ℂ) =ᵐ[volume] y) :
    h.extendOne hs σ x = (h.extendTwo hs σ y).fst := by
  have h₁ := ((h.extendOne hs σ).continuous.tendsto x).comp (truncated_tendsto x x .rfl)
  have h₂ := ((h.extendTwo hs σ).continuous.tendsto y).comp (truncated_tendsto x y he)
  have h₃ := ((WithLp.continuous_fst (p := 1) (α := Lp ℂ 2 (P.cut s))
    (β := CovectorL2 P.slab s S)).tendsto _).comp h₂
  refine tendsto_nhds_unique h₁ (h₃.congr fun j => ?_)
  change (h.extendTwo hs σ (core 2 (truncated x j))).fst = h.extendOne hs σ (core 1 _)
  rw [h.extendTwo_core,h.extendOne_core]
  rfl

end ErrorRecord
end Curvature.Aggregation.AssembledError
