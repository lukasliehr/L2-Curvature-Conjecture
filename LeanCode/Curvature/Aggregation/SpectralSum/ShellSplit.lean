import Curvature.Aggregation.ScalarSmoothing.Result
import Curvature.Aggregation.SpectralSum.TensorAnnuli

/-!
# The shells of a datum and the tests of the localized pairing

For Lemma `st:fd147-1:localized-pairing`. A datum which vanishes off `1 ≤ |ξ| ≤ A` is the sum of its
parts `h_j = 1_{I_j}h` for `0 ≤ j ≤ n` when `A < 2^{n+1}`, and `∑_j‖h_j‖² = ‖h‖²`. The tests are
the averages `G_j` of one function `G` with one fixed kernel, and their size is at most `C‖G‖`. The
measures `dV₀` and `dt dx` have comparable norms, and a pairing which is dominated by a product
costs the product of two norms.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open ScalarSmoothing (SpaceBounded len len_pos)
open Spectral hiding annulus
open SpectralSum

namespace SpectralSum

/-! ### Cauchy--Schwarz -/

/-- The finite Cauchy--Schwarz inequality in `[0,∞]`. -/
theorem sum_cauchy {ι : Type*} (s : Finset ι) (a b : ι → ℝ≥0∞) : ∑ i ∈ s, a i * b i ≤
    (∑ i ∈ s, a i ^ 2) ^ (1/2 : ℝ) * (∑ i ∈ s, b i ^ 2) ^ (1/2 : ℝ) := by
  simpa only [ENNReal.rpow_two] using
    ENNReal.inner_le_Lp_mul_Lq s a b Real.HolderConjugate.two_two

/-- An integral whose integrand is dominated by a product costs the product of two `L²` norms. -/
theorem integral_le_pair {Y E : Type*} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Y → E} {a b : Y → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (h : ∀ᵐ y ∂μ, ‖F y‖ ≤ a y * b y) :
    ‖∫ y, F y ∂μ‖ₑ ≤ eLpNorm a 2 μ * eLpNorm b 2 μ := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha.enorm hb.enorm
  have h2 (f : Y → ℝ) : eLpNorm f 2 μ = (∫⁻ y, ‖f y‖ₑ ^ (2:ℝ) ∂μ) ^ (1/2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat]
  rw [h2,h2]
  refine (enorm_integral_le_lintegral_enorm _).trans
    (le_trans (lintegral_mono_ae (h.mono fun y hy => ?_)) h1)
  rw [Pi.mul_apply,← enorm_mul,← ofReal_norm,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hy.trans (Real.le_norm_self _))

/-! ### The shells -/

/-- The part `h_j = 1_{I_j}h` of a datum. -/
def shellPart (h : Space → ℂ) (j : ℕ) : Space → ℂ := (octave j).indicator h

variable {A : ℝ} {n : ℕ} {h : Space → ℂ}

theorem shellPart_datum {E : Set Space} (d : Datum E h) (j : ℕ) :
    Datum (octave j) (shellPart h j) :=
  ⟨d.borel.indicator (octave_measurable j),fun _ hξ => indicator_of_notMem hξ _,
    d.square.indicator (octave_measurable j)⟩

theorem octave_unique {j k : ℕ} {ξ : Space} (hj : ξ ∈ octave j) (hk : ξ ∈ octave k) : j = k := by
  have h1 : (2:ℝ)^j < 2^(k+1) := hj.1.trans_lt hk.2
  have h2 : (2:ℝ)^k < 2^(j+1) := hk.1.trans_lt hj.2
  have h3 := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp h1
  have h4 := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp h2
  omega

/-- For `A < 2^{n+1}` exactly one of the shells `I_0,…,I_n` contains a given frequency of the
support. -/
theorem shellPart_apply_sum {M : Type*} [AddCommMonoid M] {F : ℂ → M} (hF : F 0 = 0)
    (hn : A < 2^(n+1)) (d : Datum (band 1 A) h) (ξ : Space) :
    ∑ j ∈ Finset.range (n+1), F (shellPart h j ξ) = F (h ξ) := by
  by_cases hξ : ξ ∈ band 1 A
  · obtain ⟨k,h1,h2⟩ := exists_nat_pow_near (y := (2:ℝ)) hξ.1 one_lt_two
    have hk : ξ ∈ octave k := ⟨h1,h2⟩
    have h3 : k ∈ Finset.range (n+1) := by
      have h4 : (2:ℝ)^k < 2^(n+1) := h1.trans_lt (hξ.2.trans_lt hn)
      exact Finset.mem_range.mpr ((pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp h4)
    rw [Finset.sum_eq_single_of_mem k h3 fun j _ hj => ?_]
    · rw [shellPart,indicator_of_mem hk]
    · rw [shellPart,indicator_of_notMem fun h5 => hj (octave_unique h5 hk),hF]
  · have h1 := d.off ξ hξ
    rw [h1,hF]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h2 : shellPart h j ξ = 0 := by
      by_cases h3 : ξ ∈ octave j
      · rw [shellPart,indicator_of_mem h3,h1]
      · rw [shellPart,indicator_of_notMem h3]
    rw [h2,hF]

/-- `∑_j‖h_j‖² = ‖h‖²`. -/
theorem shellPart_norm (hn : A < 2^(n+1)) (d : Datum (band 1 A) h) :
    ∑ j ∈ Finset.range (n+1), eLpNorm (shellPart h j) 2 volume ^ 2 = eLpNorm h 2 volume ^ 2 := by
  simp only [Initial.RadialPlancherel.square]
  rw [← lintegral_finsetSum _ fun j _ => (shellPart_datum d j).borel.enorm.pow_const 2]
  exact lintegral_congr fun ξ => shellPart_apply_sum (F := fun z : ℂ => ‖z‖ₑ ^ 2) (by simp) hn d ξ

/-! ### The tests -/

/-- One fixed kernel for all tests. -/
def testKernel : ScalarSmoothing.Kernel := Classical.choice ScalarSmoothing.exists_kernel

/-- The constant of Lemma `opt:physical` for the fixed kernel. -/
def testConstant : ℝ := testKernel.smoothing.choose

theorem testConstant_nonneg : 0 ≤ testConstant := testKernel.smoothing.choose_spec.1

/-- The test `G_j`. -/
def smoothed (G : ℝ × Space → ℂ) (j : ℕ) : ℝ × Space → ℂ := testKernel.average (len j) G

variable {S : ℝ} {G : ℝ × Space → ℂ}

theorem smoothed_regular (hG : SpaceC1 S G) (h0 : SpaceBounded S G) (j : ℕ) :
    SpaceC1 S (smoothed G j) ∧ SpaceBounded S (smoothed G j) :=
  ⟨testKernel.average_C1 hG h0 _,testKernel.average_bounded h0 j⟩

theorem root_square (a : ℝ≥0∞) : (a ^ 2) ^ (1/2 : ℝ) = a := by
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

/-- `(‖max_j|G_j|‖² + ∑_jℓ_j²‖D_xG_j‖²)^{1/2} ≤ C^{1/2}‖G‖` in `L²(dt dx)`. -/
theorem smoothed_size (hS : 0 < S) (hS1 : S ≤ 1) (hG : SpaceC1 S G) (h0 : SpaceBounded S G)
    (n : ℕ) : (eLpNorm (fun x => ⨆ j ∈ Finset.range (n+1), ‖smoothed G j x‖ₑ) 2
      (slabMeasure S) ^ 2 + ∑ j ∈ Finset.range (n+1), ENNReal.ofReal (len j ^ 2) *
        eLpNorm (cartSlope (smoothed G j)) 2 (slabMeasure S) ^ 2) ^ (1/2 : ℝ) ≤
      ENNReal.ofReal (√testConstant) * eLpNorm G 2 (slabMeasure S) := by
  have hz : SpaceC1 S (fun _ : ℝ × Space => (0:ℂ)) := by
    have h1 : spaceD (fun _ : ℝ × Space => (0:ℂ)) = fun _ => 0 :=
      funext fun x => fderiv_const_apply _
    exact ⟨continuousOn_const,fun x _ => differentiableAt_const _,h1 ▸ continuousOn_const⟩
  have h1 := (testKernel.smoothing.choose_spec.2 S n G (fun _ _ => 0) hS hS1 hG h0
    fun j _ => ⟨hz,0,fun _ _ _ => rfl⟩).1
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
  change (ENNReal.ofReal testConstant * eLpNorm G 2 (slabMeasure S) ^ 2) ^ (1/2 : ℝ) = _
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),root_square,
    ENNReal.ofReal_rpow_of_nonneg testConstant_nonneg (by norm_num),← Real.sqrt_eq_rpow]

/-- `(∑_jℓ_j²‖D_xG_j‖²)^{1/2} ≤ C^{1/2}‖G‖` in `L²(dt dx)`. -/
theorem smoothed_slopes (hS : 0 < S) (hS1 : S ≤ 1) (hG : SpaceC1 S G) (h0 : SpaceBounded S G)
    (n : ℕ) : (∑ j ∈ Finset.range (n+1), (ENNReal.ofReal (len j) *
      eLpNorm (cartSlope (smoothed G j)) 2 (slabMeasure S)) ^ 2) ^ (1/2 : ℝ) ≤
      ENNReal.ofReal (√testConstant) * eLpNorm G 2 (slabMeasure S) := by
  refine le_trans (ENNReal.rpow_le_rpow ?_ (by norm_num)) (smoothed_size hS hS1 hG h0 n)
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (self_le_add_left _ _)
  rw [mul_pow,ENNReal.ofReal_pow (len_pos j).le]

end SpectralSum

/-! ### The measures -/

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters B}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-- `dV₀ ≤ K² dt dx`. -/
theorem flat_le_slab : X.dV₀ ≤ ENNReal.ofReal (C.K ^ 2) • slabMeasure S := by
  rw [slabMeasure,← closedSlab_prod,X.flat_density,← withDensity_const]
  refine withDensity_mono ((ae_restrict_mem (slab_measurable S)).mono fun x hx => ?_)
  exact ENNReal.ofReal_le_ofReal (X.rho_bounds hx.1).2

/-- `‖f‖_{L²(dV₀)} ≤ K‖f‖_{L²(dt dx)}`. -/
theorem flat_le_slab_norm (f : ℝ × Space → ℝ) :
    eLpNorm f 2 X.dV₀ ≤ ENNReal.ofReal C.K * eLpNorm f 2 (slabMeasure S) := by
  have hK : 0 < C.K := zero_lt_one.trans_le C.one_le_K
  refine (eLpNorm_mono_measure f X.flat_le_slab).trans_eq ?_
  rw [norm_smul_two (slabMeasure S) f (pow_pos hK 2),Real.sqrt_sq hK.le]

/-- A continuous function on the slab with bounded support is integrable for `dV₀`. -/
theorem flat_integrable {f : ℝ × Space → ℂ} (hf : ContinuousOn f (closedSlab S))
    (h0 : SpaceBounded S f) : Integrable f X.dV₀ :=
  ((h0.integrable hf).smul_measure ENNReal.ofReal_ne_top).mono_measure X.flat_le_slab

/-- `A_zh = ∑_jA_zh_j` on the slab. -/
theorem out_shells {z : ℝ × Space → Sphere → ℝ} (hz : SmoothAmp S z) {A : ℝ} {n : ℕ}
    {h : Space → ℂ} (hn : A < 2^(n+1)) (d : Datum (band 1 A) h) {x : ℝ × Space}
    (hx : x.1 ∈ Icc 0 S) :
    X.out z h x = ∑ j ∈ Finset.range (n+1), X.out z (shellPart h j) x := by
  refine (X.synth_sum _ hx (hz.ofReal.fibre hx) (fun j _ => ?_)
    fun ξ => shellPart_apply_sum (F := id) rfl hn d ξ).symm
  exact ((shellPart_datum d j).mono (octave_band j)).integrable (band_support (by positivity))

end SignedPrefix

end Curvature.Aggregation
