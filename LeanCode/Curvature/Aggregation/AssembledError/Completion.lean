import Curvature.Aggregation.AssembledError.Record

/-!
# The weighted completions of the annular data

For `st:zp-s147:errors`. The space `𝒟` consists of the classes in `L²(dξ)` with support in some
annulus `0 < c ≤ λ ≤ C`. Its completion in the norm `‖λ^i f‖₂` is the space of measurable classes
`f` with `λ^i f ∈ L²(dξ)`, that is `L²(λ^{2i} dξ)`. The truncations to `1/j ≤ λ ≤ j` belong to `𝒟`
and converge in this norm, at all weights with the same sequence.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Sobolev (Domain)
open Strichartz (Annular radialPower spectralNorm)

variable {f g : Domain 3 → ℂ} {i j : ℕ}

/-! ### The annular data -/

/-- Two annuli lie in a larger one. -/
theorem annular_combine (hf : Annular f) (hg : Annular g) (a b : ℂ) :
    Annular fun ξ => a * f ξ + b * g ξ := by
  obtain ⟨r₁,r₂,h₁,h₂,h₃⟩ := hf.support
  obtain ⟨s₁,s₂,k₁,k₂,k₃⟩ := hg.support
  refine ⟨(hf.memLp.const_mul a).add (hg.memLp.const_mul b),min r₁ s₁,max r₂ s₂,lt_min h₁ k₁,
    (min_le_left _ _).trans_lt (h₂.trans_le (le_max_left _ _)),?_⟩
  filter_upwards [h₃,k₃] with ξ hξ hξ' hn
  rw [hξ fun h => hn ⟨(min_le_left _ _).trans h.1,h.2.trans (le_max_left _ _)⟩,
    hξ' fun h => hn ⟨(min_le_right _ _).trans h.1,h.2.trans (le_max_right _ _)⟩]
  simp

/-- The space `𝒟` of classes in `L²(dξ)` supported a.e. in some annulus. -/
def annularData : Submodule ℂ (Lp ℂ 2 (volume : Measure (Domain 3))) where
  carrier := {f | Annular f}
  zero_mem' := Annular.zero.congr (Lp.coeFn_zero _ _ _).symm
  add_mem' {f g} hf hg := by
    refine (annular_combine hf hg 1 1).congr ?_
    filter_upwards [Lp.coeFn_add f g] with ξ hξ
    rw [hξ,Pi.add_apply,one_mul,one_mul]
  smul_mem' c f hf := by
    refine (annular_combine hf hf c 0).congr ?_
    filter_upwards [Lp.coeFn_smul c f] with ξ hξ
    rw [hξ,Pi.smul_apply,smul_eq_mul,zero_mul,add_zero]

theorem annularData_rep (f : annularData) : Annular (f.val : Domain 3 → ℂ) := f.property

/-- Every annular function represents an element of `𝒟`. -/
theorem exists_annularData (hf : Annular f) :
    ∃ F : annularData, (F.val : Domain 3 → ℂ) =ᵐ[volume] f :=
  ⟨⟨hf.memLp.toLp f,hf.congr hf.memLp.coeFn_toLp.symm⟩,hf.memLp.coeFn_toLp⟩

/-! ### The weighted spaces -/

/-- The measure `λ^{2i} dξ`. -/
def weighted (i : ℕ) : Measure (Domain 3) := volume.withDensity fun ξ => ‖ξ‖ₑ ^ (2*i)

theorem weight_measurable (i : ℕ) : Measurable fun ξ : Domain 3 => ‖ξ‖ₑ ^ (2*i) :=
  measurable_enorm.pow_const _

theorem weighted_ac (i : ℕ) : weighted i ≪ volume := withDensity_absolutelyContinuous _ _

theorem ne_zero_ae : ∀ᵐ ξ : Domain 3, ξ ≠ 0 := by
  rw [ae_iff]
  simp

theorem volume_ac (i : ℕ) : (volume : Measure (Domain 3)) ≪ weighted i :=
  withDensity_absolutelyContinuous' (weight_measurable i).aemeasurable
    (ne_zero_ae.mono fun _ h => pow_ne_zero _ (enorm_ne_zero.mpr h))

/-- The two measures have the same null sets, hence the same classes of functions. -/
theorem weighted_ae {p : Domain 3 → Prop} : (∀ᵐ ξ ∂weighted i, p ξ) ↔ ∀ᵐ ξ, p ξ :=
  ⟨fun h => (volume_ac i).ae_le h,fun h => (weighted_ac i).ae_le h⟩

theorem weighted_lintegral (F : Domain 3 → ℝ≥0∞) :
    ∫⁻ ξ, F ξ ∂weighted i = ∫⁻ ξ, ‖ξ‖ₑ ^ (2*i) * F ξ :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _ (weight_measurable i)
    (.of_forall fun _ => ENNReal.pow_lt_top enorm_lt_top) F

theorem square_norm {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : α → ℂ) :
    eLpNorm F 2 μ = (∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ) ^ (1/2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp

/-- The norm of `L²(λ^{2i}dξ)` is the weighted norm `‖λ^i f‖₂`. -/
theorem weighted_norm (i : ℕ) (f : Domain 3 → ℂ) :
    eLpNorm f 2 (weighted i) = spectralNorm (radialPower i f) := by
  rw [spectralNorm,square_norm,square_norm,weighted_lintegral]
  refine congrArg (· ^ (1/2 : ℝ)) (lintegral_congr fun ξ => ?_)
  rw [radialPower,enorm_mul,enorm_pow,mul_pow,← pow_mul,mul_comm i 2]
  have h : ‖(‖ξ‖:ℂ)‖ₑ = ‖ξ‖ₑ := by
    rw [← ofReal_norm,Complex.norm_real,norm_norm,ofReal_norm]
  rw [h]

theorem weighted_measurable (h : AEStronglyMeasurable f (weighted i)) :
    AEStronglyMeasurable f volume := h.mono_ac (volume_ac i)

/-- A class belongs to the completion at weight i exactly for `λ^i f ∈ L²(dξ)`. -/
theorem weighted_mem (hf : AEStronglyMeasurable f volume) :
    MemLp f 2 (weighted i) ↔ MemLp (radialPower i f) 2 volume := by
  have hm : AEStronglyMeasurable (radialPower i f) volume :=
    ((Complex.continuous_ofReal.comp continuous_norm).pow i).aestronglyMeasurable.mul hf
  refine ⟨fun h => ⟨hm,?_⟩,fun h => ⟨hf.mono_ac (weighted_ac i),?_⟩⟩
  · exact (weighted_norm i f).symm.trans_lt h.2
  · exact (weighted_norm i f).trans_lt h.2

theorem annular_weighted (hf : Annular f) (i : ℕ) : MemLp f 2 (weighted i) := by
  refine (weighted_mem hf.memLp.1).mpr ?_
  obtain ⟨r₁,r₂,h₁,h₂,h₃⟩ := hf.support
  refine (hf.memLp.const_mul ((r₂:ℂ) ^ i)).mono
    (((Complex.continuous_ofReal.comp continuous_norm).pow i).aestronglyMeasurable.mul
      hf.memLp.1) ?_
  filter_upwards [h₃] with ξ hξ
  by_cases h : ξ ∈ {ξ : Domain 3 | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}
  · rw [radialPower,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
      norm_norm,Real.norm_of_nonneg (h₁.trans h₂).le]
    gcongr
    exact h.2
  · rw [radialPower,hξ h,mul_zero,mul_zero]

/-- The completion of `𝒟` in the norm `‖λ^i f‖₂`, realized by measurable classes. -/
abbrev Completed (i : ℕ) : Type := Lp ℂ 2 (weighted i)

/-- The inclusion of `𝒟` in its completion at weight i. -/
def core (i : ℕ) : annularData →ₗ[ℂ] Completed i where
  toFun f := (annular_weighted (annularData_rep f) i).toLp _
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (annular_weighted (annularData_rep (f + g)) i),
      MemLp.coeFn_toLp (annular_weighted (annularData_rep f) i),
      MemLp.coeFn_toLp (annular_weighted (annularData_rep g) i),
      Lp.coeFn_add ((annular_weighted (annularData_rep f) i).toLp _)
        ((annular_weighted (annularData_rep g) i).toLp _),
      (weighted_ac i).ae_le (Lp.coeFn_add f.val g.val)] with ξ h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,Pi.add_apply,h₂,h₃]
    exact h₅
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (annular_weighted (annularData_rep (c • f)) i),
      MemLp.coeFn_toLp (annular_weighted (annularData_rep f) i),
      Lp.coeFn_smul c ((annular_weighted (annularData_rep f) i).toLp _),
      (weighted_ac i).ae_le (Lp.coeFn_smul c f.val)] with ξ h₁ h₂ h₃ h₄
    rw [h₁,RingHom.id_apply,h₃,Pi.smul_apply,h₂]
    exact h₄

theorem core_ae (i : ℕ) (f : annularData) :
    (core i f : Domain 3 → ℂ) =ᵐ[volume] (f.val : Domain 3 → ℂ) :=
  weighted_ae.mp (MemLp.coeFn_toLp (annular_weighted (annularData_rep f) i))

theorem core_norm (i : ℕ) (f : annularData) :
    ENNReal.ofReal ‖core i f‖ = spectralNorm (radialPower i (f.val : Domain 3 → ℂ)) := by
  have h := annular_weighted (annularData_rep f) i
  rw [← weighted_norm,← eLpNorm_congr_ae h.coeFn_toLp,Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rfl

/-! ### Truncations -/

/-- The truncation of `f` to the annulus `1/(j+1) ≤ λ ≤ j+1`. -/
def truncate (j : ℕ) (f : Domain 3 → ℂ) : Domain 3 → ℂ :=
  {ξ : Domain 3 | 1/((j:ℝ)+1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (j:ℝ)+1}.indicator f

theorem annulus_measurable (a b : ℝ) : MeasurableSet {ξ : Domain 3 | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b} :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

/-- The truncations of a class in the completion belong to `𝒟`. -/
theorem truncate_annular (h : MemLp f 2 (weighted i)) (j : ℕ) : Annular (truncate j f) := by
  have hj : (0:ℝ) < (j:ℝ) + 1 := by positivity
  have hf := weighted_measurable h.1
  have hm := (weighted_mem hf).mp h
  have hL : MemLp (truncate j f) 2 volume := by
    refine (hm.const_mul (((j:ℂ)+1) ^ i)).mono (hf.indicator (annulus_measurable _ _))
      (.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ {ξ : Domain 3 | 1/((j:ℝ)+1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (j:ℝ)+1}
    · have h₁ : 1 ≤ ((j:ℝ)+1) * ‖ξ‖ := by
        have := hξ.1
        rwa [div_le_iff₀ hj,mul_comm] at this
      have h₂ : ‖((j:ℂ)+1) ^ i * radialPower i f ξ‖ = (((j:ℝ)+1) * ‖ξ‖) ^ i * ‖f ξ‖ := by
        rw [radialPower,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,norm_norm,mul_pow,
          mul_assoc]
        have : ‖(j:ℂ)+1‖ = (j:ℝ)+1 := by
          have h := Complex.norm_natCast (j+1)
          rwa [Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one] at h
        rw [this]
      rw [truncate,indicator_of_mem hξ,h₂]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h₁)
    · rw [truncate,indicator_of_notMem hξ,norm_zero]
      exact norm_nonneg _
  refine .of_memLp hL (r₁ := 1/((j:ℝ)+1)) (r₂ := (j:ℝ)+2) (by positivity) ?_ fun ξ hξ => ?_
  · have : 1/((j:ℝ)+1) ≤ 1 := by
      rw [div_le_one hj]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · exact indicator_of_notMem (fun h => hξ ⟨h.1,h.2.trans (by linarith)⟩) _

/-- The truncations converge in the weighted norm. The sequence does not depend on the weight. -/
theorem truncate_tendsto (h : MemLp f 2 (weighted i)) :
    Tendsto (fun j => eLpNorm (truncate j f - f) 2 (weighted i)) atTop (𝓝 0) := by
  have hi : ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 ∂weighted i ≠ ⊤ := by
    have h₁ := h.2.ne
    rw [square_norm] at h₁
    exact fun h₂ => h₁ (by rw [h₂]; simp)
  have hl : Tendsto (fun j => ∫⁻ ξ, ‖(truncate j f - f) ξ‖ₑ ^ 2 ∂weighted i) atTop
      (𝓝 (∫⁻ _, 0 ∂weighted i)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun ξ => ‖f ξ‖ₑ ^ 2) (fun j => ?_)
      (fun j => .of_forall fun ξ => ?_) hi ?_
    · exact ((h.1.indicator (annulus_measurable _ _)).sub h.1).enorm.pow_const 2
    · change ‖truncate j f ξ - f ξ‖ₑ ^ 2 ≤ ‖f ξ‖ₑ ^ 2
      by_cases hξ : ξ ∈ {ξ : Domain 3 | 1/((j:ℝ)+1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (j:ℝ)+1}
      · rw [truncate,indicator_of_mem hξ,sub_self]
        simp
      · rw [truncate,indicator_of_notMem hξ,zero_sub,enorm_neg]
    · refine weighted_ae.mpr (ne_zero_ae.mono fun ξ hξ => ?_)
      have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      obtain ⟨k₁,hk₁⟩ := exists_nat_gt (1/‖ξ‖)
      obtain ⟨k₂,hk₂⟩ := exists_nat_gt ‖ξ‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k₁,eventually_ge_atTop k₂] with j h₁ h₂
      have h₁' : (k₁:ℝ) ≤ j := by exact_mod_cast h₁
      have h₂' : (k₂:ℝ) ≤ j := by exact_mod_cast h₂
      have hm : ξ ∈ {ξ : Domain 3 | 1/((j:ℝ)+1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (j:ℝ)+1} := by
        refine ⟨?_,by linarith⟩
        have h₃ : 1/‖ξ‖ < (j:ℝ)+1 := by linarith
        rw [div_lt_iff₀ hp] at h₃
        rw [div_le_iff₀ (by positivity)]
        linarith
      change 0 = ‖truncate j f ξ - f ξ‖ₑ ^ 2
      rw [truncate,indicator_of_mem hm,sub_self]
      simp
  simp only [square_norm]
  rw [lintegral_zero] at hl
  have h₀ := (ENNReal.continuous_rpow_const (y := (1/2:ℝ))).tendsto 0 |>.comp hl
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h₀

/-- The truncation as an element of `𝒟`. -/
def truncated (f : Completed i) (j : ℕ) : annularData :=
  (exists_annularData (truncate_annular (Lp.memLp f) j)).choose

theorem truncated_ae (f : Completed i) (j : ℕ) :
    ((truncated f j).val : Domain 3 → ℂ) =ᵐ[volume] truncate j f :=
  (exists_annularData (truncate_annular (Lp.memLp f) j)).choose_spec

/-- The same truncations converge at every weight at which `f` has finite norm. -/
theorem truncated_tendsto {k : ℕ} (f : Completed i) (g : Completed k)
    (h : (f : Domain 3 → ℂ) =ᵐ[volume] g) :
    Tendsto (fun j => core k (truncated f j)) atTop (𝓝 g) := by
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr ?_
  refine (truncate_tendsto (Lp.memLp g)).congr fun j => eLpNorm_congr_ae ?_
  refine weighted_ae.mpr ?_
  filter_upwards [core_ae k (truncated f j),truncated_ae f j,h] with ξ h₁ h₂ h₃
  rw [Pi.sub_apply,Pi.sub_apply,h₁,h₂,truncate,truncate,indicator_apply,indicator_apply,h₃]

/-- `𝒟` is dense in its completion. -/
theorem core_dense (i : ℕ) : DenseRange (core i) := fun f =>
  mem_closure_of_tendsto (truncated_tendsto f f .rfl) (.of_forall fun _ => ⟨_,rfl⟩)

end Curvature.Aggregation.AssembledError
