import Curvature.Analysis.Elementary.Schur
import Curvature.Measure.ExtendedHolder
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integration facts for the cap estimates

Remark `st:aggregation:fixed-boundary:background`, items (1), (7), (27), (29), (32), (37), (41), and
the product integrals in the first item of Remark `st:a17-b2-geometry:background`. The assertions
are library results in the form of the remarks. In (7) the statement in extended nonnegative numbers
includes the infinite square sum and the bound zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology ComplexConjugate InnerProductSpace
noncomputable section

namespace Curvature.Aggregation.CapInputs.Background

/-! ### Sums -/

section Sums

variable {I J : Type*}

/-- Item (1). An absolutely summable family in a complete group is summable. -/
theorem norm_sums {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : I → E}
    (hf : Summable fun i => ‖f i‖) :
    Summable f ∧ HasSum f (∑' i, f i) ∧ ‖∑' i, f i‖ ≤ ∑' i, ‖f i‖ :=
  ⟨.of_norm hf,(Summable.of_norm hf).hasSum,norm_tsum_le_tsum_norm hf⟩

theorem geometric {K : Type*} [NormedDivisionRing K] {z : K} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ => z ^ j) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz

variable {R : Type*} [NormedRing R] [CompleteSpace R]

/-- Item (1). The product family of two absolutely summable families. -/
theorem products {f : I → R} {g : J → R} (hf : Summable fun i => ‖f i‖)
    (hg : Summable fun j => ‖g j‖) : Summable (fun x : I × J => ‖f x.1 * g x.2‖) ∧
      HasSum (fun x : I × J => f x.1 * g x.2) ((∑' i, f i) * ∑' j, g j) := by
  have h := hf.mul_norm hg
  refine ⟨h,?_⟩
  rw [tsum_mul_tsum_of_summable_norm hf hg]
  exact (Summable.of_norm h).hasSum

/-- Item (1). The same sum by degrees. -/
theorem degrees {f g : ℕ → R} (hf : Summable fun i => ‖f i‖) (hg : Summable fun j => ‖g j‖) :
    Summable (fun n => ‖∑ k ∈ Finset.range (n+1), f k * g (n-k)‖) ∧
      HasSum (fun n => ∑ k ∈ Finset.range (n+1), f k * g (n-k)) ((∑' i, f i) * ∑' j, g j) :=
  ⟨summable_norm_sum_mul_range_of_summable_norm hf hg,hasSum_sum_range_mul_of_summable_norm hf hg⟩

/-- Item (7) in extended nonnegative numbers. The square sum can be infinite and `B` can vanish. -/
theorem schur {k : I → I → ℝ≥0∞} (hk : ∀ i j, k i j = k j i) {B : ℝ≥0∞}
    (hB : ∀ i, ∑' j, k i j ≤ B) (z : I → ℝ≥0∞) :
    ∑' p : I × I, k p.1 p.2 * z p.1 * z p.2 ≤ B * ∑' i, z i ^ 2 := by
  have h₁ : ∑' p : I × I, k p.1 p.2 * z p.1 ^ 2 ≤ B * ∑' i, z i ^ 2 := by
    rw [ENNReal.tsum_prod (f := fun i j => k i j * z i ^ 2),← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [ENNReal.tsum_mul_right]
    gcongr
    exact hB i
  have h₂ : ∑' p : I × I, k p.1 p.2 * z p.2 ^ 2 ≤ B * ∑' i, z i ^ 2 := by
    refine le_of_eq_of_le ?_ h₁
    rw [← (Equiv.prodComm I I).tsum_eq]
    exact tsum_congr fun p => by rw [Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,hk]
  have h₃ (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
    rcases eq_or_ne a ⊤ with rfl | ha
    · simp
    rcases eq_or_ne b ⊤ with rfl | hb
    · simp
    lift a to NNReal using ha
    lift b to NNReal using hb
    exact_mod_cast (by simpa only [mul_assoc] using two_mul_le_add_sq a b :
      2 * (a * b) ≤ a ^ 2 + b ^ 2)
  have h : 2 * ∑' p : I × I, k p.1 p.2 * z p.1 * z p.2 ≤ 2 * (B * ∑' i, z i ^ 2) := by
    rw [← ENNReal.tsum_mul_left,two_mul (B * _)]
    refine le_trans ?_ (add_le_add h₁ h₂)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun p => ?_
    calc 2 * (k p.1 p.2 * z p.1 * z p.2) = k p.1 p.2 * (2 * (z p.1 * z p.2)) := by ring
      _ ≤ k p.1 p.2 * (z p.1 ^ 2 + z p.2 ^ 2) := by gcongr; exact h₃ _ _
      _ = _ := mul_add _ _ _
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h

/-- Item (7) for real kernels with a finite square sum. If `B = 0`, the matrix vanishes. -/
theorem schur_real {k : I → I → ℝ} (h₀ : ∀ i j, 0 ≤ k i j) (hk : ∀ i j, k i j = k j i) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ i, ∑' j, ENNReal.ofReal (k i j) ≤ ENNReal.ofReal B) :
    (∀ z : I → ℝ, (∀ i, 0 ≤ z i) → Summable (fun i => z i ^ 2) →
      Summable (fun p : I × I => k p.1 p.2 * z p.1 * z p.2) ∧
        ∑' p : I × I, k p.1 p.2 * z p.1 * z p.2 ≤ B * ∑' i, z i ^ 2) ∧
    (B = 0 → ∀ i j, k i j = 0) := by
  refine ⟨fun z hz hs => ?_,fun hb i j => ?_⟩
  · have h₁ (j) : ∑' i, ENNReal.ofReal (k i j) ≤ ENNReal.ofReal B := by
      simpa only [hk _ j] using hB j
    have hp (p : I × I) : 0 ≤ k p.1 p.2 * z p.1 * z p.2 :=
      mul_nonneg (mul_nonneg (h₀ _ _) (hz _)) (hz _)
    have h := (discrete_schur h₀ hB₀ hB₀ hB h₁ hz hz hs hs).1
    have hc : √(B*B) * √(∑' a, z a ^ 2) * √(∑' b, z b ^ 2) = B * ∑' i, z i ^ 2 := by
      rw [Real.sqrt_mul_self hB₀,mul_assoc,Real.mul_self_sqrt (tsum_nonneg fun i => sq_nonneg _)]
    rw [hc] at h
    have hsum : Summable fun p : I × I => k p.1 p.2 * z p.1 * z p.2 := by
      have hn : ∑' p : I × I, ENNReal.ofReal (k p.1 p.2 * z p.1 * z p.2) ≠ ⊤ :=
        (h.trans_lt ENNReal.ofReal_lt_top).ne
      exact (ENNReal.summable_toReal hn).congr fun p => ENNReal.toReal_ofReal (hp p)
    refine ⟨hsum,?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB₀ (tsum_nonneg fun i => sq_nonneg _)),
      ENNReal.ofReal_tsum_of_nonneg hp hsum]
    exact h
  · have h := (ENNReal.le_tsum j).trans (hB i)
    rw [hb,ENNReal.ofReal_zero,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at h
    exact le_antisymm h (h₀ i j)

end Sums

/-! ### Bochner integrals and limits -/

section Bochner

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Item (27). -/
theorem bochner [CompleteSpace E] [CompleteSpace F] {f : X → E} :
    (AEStronglyMeasurable f μ → (Integrable (fun x => ‖f x‖) μ ↔ Integrable f μ)) ∧
    (Integrable f μ → ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ ∧
      ∀ L : E →L[ℝ] F, ∫ x, L (f x) ∂μ = L (∫ x, f x ∂μ)) :=
  ⟨integrable_norm_iff,fun hf => ⟨norm_integral_le_integral_norm f,
    fun L => L.integral_comp_comm hf⟩⟩

/-- Item (27) for the pairing with a fixed vector in both slots of a Hilbert space. The pairing is
linear in its second slot. -/
theorem pairings {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {f : X → H} (hf : Integrable f μ) (v : H) :
    ∫ x, ⟪v,f x⟫_ℂ ∂μ = ⟪v,∫ x, f x ∂μ⟫_ℂ ∧ ∫ x, ⟪f x,v⟫_ℂ ∂μ = ⟪∫ x, f x ∂μ,v⟫_ℂ ∧
      ∀ w : H, ⟪w,v⟫_ℂ = conj ⟪v,w⟫_ℂ := by
  have h := integral_inner (𝕜 := ℂ) hf v
  refine ⟨h,?_,fun w => (inner_conj_symm w v).symm⟩
  rw [← inner_conj_symm,← h,← integral_conj]
  exact integral_congr_ae (.of_forall fun x => (inner_conj_symm _ _).symm)

/-- Item (29), dominated convergence for Banach space values. -/
theorem dominated {f : ℕ → X → E} {g : X → E} {b : X → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (hb : Integrable b μ)
    (h : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ b x) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
  tendsto_integral_of_dominated_convergence b hf hb h hl

/-- Item (29), the lower limit of nonnegative integrals. -/
theorem lower_limit {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    ∫⁻ x, liminf (fun n => f n x) atTop ∂μ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop :=
  lintegral_liminf_le hf

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Item (29), Hölder's inequality for nonnegative functions and for lengths. -/
theorem holder {p q : ℝ} (hpq : p.HolderConjugate q) :
    (∀ f g : X → ℝ≥0∞, AEMeasurable f μ → AEMeasurable g μ →
      ∫⁻ x, f x * g x ∂μ ≤ (∫⁻ x, f x ^ p ∂μ) ^ (1/p) * (∫⁻ x, g x ^ q ∂μ) ^ (1/q)) ∧
    ∀ (f : X → E) (g : X → F), MemLp f (ENNReal.ofReal p) μ → MemLp g (ENNReal.ofReal q) μ →
      Integrable (fun x => ‖f x‖ * ‖g x‖) μ ∧ ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
        (∫ x, ‖f x‖ ^ p ∂μ) ^ (1/p) * (∫ x, ‖g x‖ ^ q ∂μ) ^ (1/q) := by
  refine ⟨fun f g hf hg => ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf hg,fun f g hf hg => ?_⟩
  haveI : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos hpq.pos,← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
      ← ENNReal.ofReal_add hpq.inv_nonneg hpq.symm.inv_nonneg,hpq.inv_add_inv_eq_one]
    simp
  exact ⟨hf.norm.integrable_mul hg.norm,
    by simpa only [norm_norm] using integral_mul_norm_le_Lp_mul_Lq hpq hf.norm hg.norm⟩

/-- Item (29) for `p = q = 2`. -/
theorem holder_two {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ ∧
      |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h2 : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have he : ENNReal.ofReal 2 = 2 := by norm_num
  obtain ⟨hi,h⟩ := (holder (μ := μ) (E := ℝ) (F := ℝ) h2).2 f g (by rwa [he]) (by rwa [he])
  refine ⟨hf.integrable_mul hg,?_⟩
  simp only [Real.norm_eq_abs] at h
  have hn := norm_integral_le_integral_norm (μ := μ) fun x => f x * g x
  simp only [Real.norm_eq_abs,abs_mul] at hn
  refine hn.trans (h.trans_eq ?_)
  have hs (x : ℝ) : |x| ^ (2:ℝ) = x ^ 2 := by rw [Real.rpow_two,sq_abs]
  simp only [hs,← Real.sqrt_eq_rpow]

end Bochner

/-! ### Changes of variables and the fundamental theorem -/

section Change

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Item (32) for scalar and vector inputs. Only the injectivity of the diffeomorphism is used. -/
theorem change_variables {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set V} {φ : V → V} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    (hi : InjOn φ U) {Q : Set V} (hQ : MeasurableSet Q) (hs : Q ⊆ U) :
    (∀ g : V → ℝ≥0∞, ∫⁻ y in φ '' Q, g y =
      ∫⁻ x in Q, ENNReal.ofReal |(fderiv ℝ φ x).det| * g (φ x)) ∧
    (∀ g : V → E, (IntegrableOn g (φ '' Q) ↔
        IntegrableOn (fun x => |(fderiv ℝ φ x).det| • g (φ x)) Q) ∧
      ∫ y in φ '' Q, g y = ∫ x in Q, |(fderiv ℝ φ x).det| • g (φ x)) ∧
    ∀ q : V → ℝ≥0∞, Measurable q → ∀ g : V → ℝ≥0∞, Measurable g →
      ∫⁻ y in φ '' Q, g y ∂(volume.withDensity q) =
        ∫⁻ x in Q, q (φ x) * ENNReal.ofReal |(fderiv ℝ φ x).det| * g (φ x) := by
  have hd : ∀ x ∈ Q, HasFDerivWithinAt φ (fderiv ℝ φ x) Q x := fun x hx =>
    (((hφ.contDiffAt (hU.mem_nhds (hs hx))).differentiableAt (by simp)).hasFDerivAt
      ).hasFDerivWithinAt
  have hj := hi.mono hs
  have h₁ (g : V → ℝ≥0∞) : ∫⁻ y in φ '' Q, g y =
      ∫⁻ x in Q, ENNReal.ofReal |(fderiv ℝ φ x).det| * g (φ x) :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hQ hd hj g
  refine ⟨h₁,fun g => ⟨integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hQ hd hj g,
    integral_image_eq_integral_abs_det_fderiv_smul volume hQ hd hj g⟩,fun q hq g hg => ?_⟩
  have hm : MeasurableSet (φ '' Q) := measurable_image_of_fderivWithin hQ hd hj
  rw [restrict_withDensity hm,lintegral_withDensity_eq_lintegral_mul _ hq hg,h₁]
  exact lintegral_congr fun x => by
    rw [Pi.mul_apply]
    ring

/-- Item (37). -/
theorem fundamental {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ}
    (hab : a ≤ b) {v v' : ℝ → E} :
    (ContinuousOn v (Icc a b) → (∀ s ∈ Ioo a b, HasDerivAt v (v' s) s) →
      IntervalIntegrable v' volume a b → ∫ s in a..b, v' s = v b - v a) ∧
    (ContDiffOn ℝ 1 v (Icc a b) → ∫ s in a..b, derivWithin v (Icc a b) s = v b - v a) := by
  refine ⟨fun hc hd hi => intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi,
    fun hv => ?_⟩
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hc : ContinuousOn (derivWithin v (Icc a b)) (Icc a b) :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hv.continuousOn
    (fun s hs => ?_) ?_
  · exact ((hv.differentiableOn (by simp) s (Ioo_subset_Icc_self hs)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  · exact (hc.mono (uIcc_of_le hab).subset).intervalIntegrable

end Change

/-! ### Iterated integrals -/

section Product

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- Item (41) and the first item of the second remark for nonnegative functions. Every σ-finite
measure is s-finite. -/
theorem tonelli [SFinite ν] {f : X × Y → ℝ≥0∞} :
    (AEMeasurable f (μ.prod ν) → ∫⁻ z, f z ∂μ.prod ν = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ ∧
      ∀ [SFinite μ], ∫⁻ z, f z ∂μ.prod ν = ∫⁻ y, ∫⁻ x, f (x,y) ∂μ ∂ν) ∧
    (Measurable f → Measurable fun x => ∫⁻ y, f (x,y) ∂ν) :=
  ⟨fun hf => ⟨lintegral_prod f hf,fun {_} => lintegral_prod_symm f hf⟩,
    fun hf => hf.lintegral_prod_right'⟩

/-- A σ-finite measure is the sum of its restrictions to the differences of an exhaustion by sets
of finite measure. -/
theorem sigma_sfinite [SigmaFinite μ] : SFinite μ ∧
    (∀ n, IsFiniteMeasure (μ.restrict (disjointed (spanningSets μ) n))) ∧
    μ = Measure.sum fun n => μ.restrict (disjointed (spanningSets μ) n) := by
  refine ⟨inferInstance,fun n => ⟨?_⟩,?_⟩
  · rw [Measure.restrict_apply_univ]
    exact (measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top μ n)
  · rw [← Measure.restrict_iUnion (disjoint_disjointed _)
      (MeasurableSet.disjointed (measurableSet_spanningSets μ)),iUnion_disjointed,
      iUnion_spanningSets,Measure.restrict_univ]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Item (41), measurability of parameter integrals, with the value zero on nonintegrable
sections. -/
theorem parameters [SFinite ν] {f : X × Y → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun x => ∫ y, f (x,y) ∂ν) ∧
      ∀ x, ¬ Integrable (fun y => f (x,y)) ν → ∫ y, f (x,y) ∂ν = 0 :=
  ⟨hf.integral_prod_right',fun _ h => integral_undef h⟩

/-- Item (41). In finite dimension measurable and strongly measurable functions agree. -/
theorem strong_iff [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : X → E} :
    StronglyMeasurable f ↔ Measurable f := by
  haveI := FiniteDimensional.proper ℝ E
  exact stronglyMeasurable_iff_measurable

/-- Item (41) and the first item of the second remark for integrable functions. The Bochner
integral is zero for nonintegrable functions and for values in an incomplete space. -/
theorem fubini [SFinite μ] [SFinite ν] {f : X × Y → E} (hf : Integrable f (μ.prod ν)) :
    ∫ z, f z ∂μ.prod ν = ∫ x, ∫ y, f (x,y) ∂ν ∂μ ∧
      ∫ z, f z ∂μ.prod ν = ∫ y, ∫ x, f (x,y) ∂μ ∂ν :=
  ⟨integral_prod f hf,integral_prod_symm f hf⟩

theorem conventions (f : X → E) : (¬ Integrable f μ → ∫ x, f x ∂μ = 0) ∧
    (¬ CompleteSpace E → ∫ x, f x ∂μ = 0) :=
  ⟨integral_undef,integral_of_not_completeSpace⟩

end Product

end Curvature.Aggregation.CapInputs.Background
