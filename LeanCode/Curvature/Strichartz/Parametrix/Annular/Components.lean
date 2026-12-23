import Curvature.Aggregation.Lengths
import Curvature.Strichartz.Parametrix.Energy.Fourth
import Curvature.Strichartz.Parametrix.Windows

/-!
# One amplitude on one annulus

Theorem `ST:cor:strichl4`, the bounds for a single amplitude `a` with `|a| ≤ C_b^m` and a datum
`λ^m g` on the annulus `μ/2 ≤ |ξ| ≤ 2μ`. For `μ = 2^j` the spacetime `L⁴` bound follows from the
dispersive hypothesis, and for small `μ` from the pointwise bound and the interpolation on each
slice.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Real Manifold Topology
noncomputable section

universe w

namespace Curvature.Strichartz

open Angular (Sphere)
open Harmonic (X)
open Restart.Completed.Annular (phaseIntegral)
open Sobolev (Domain)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4

section Arrays

variable {Y ι : Type*} [MeasurableSpace Y] [Fintype ι] {ν : Measure Y}
    {G : Y → PiLp 2 fun _ : ι => ℂ}

/-- The norm of an array is at most the sum of the norms of its entries. -/
theorem array_length_le (v : PiLp 2 fun _ : ι => ℂ) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  rw [array_norm]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => norm_nonneg _,?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _

theorem array_bound (hG : ∀ i, AEStronglyMeasurable (fun y => G y i) ν) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {c : ℝ≥0∞} (hc : ∀ i, eLpNorm (fun y => G y i) p ν ≤ c) :
    eLpNorm G p ν ≤ Fintype.card ι * c := by
  have h₁ : eLpNorm G p ν ≤ eLpNorm (∑ i, fun y => ‖G y i‖) p ν := by
    refine eLpNorm_mono_real fun y => ?_
    rw [Finset.sum_apply]
    exact array_length_le (G y)
  refine h₁.trans ((eLpNorm_sum_le (fun i _ => (hG i).norm) hp).trans ?_)
  refine (Finset.sum_le_sum fun i _ => (eLpNorm_norm (fun y => G y i)).le.trans (hc i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem array_measurable (hG : ∀ i, AEStronglyMeasurable (fun y => G y i) ν) :
    AEStronglyMeasurable G ν :=
  (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
    (aemeasurable_pi_iff.mpr fun i => (hG i).aemeasurable).aestronglyMeasurable

end Arrays

section Profile

variable {κ : ℝ → ℝ} (K : Auxiliary κ)

/-- The profile `κ_m(r) = r^m κ(r)`. -/
def radialProfile (κ : ℝ → ℝ) (m : ℕ) (r : ℝ) : ℂ := (Auxiliary.power κ m r : ℂ)

include K in
theorem Auxiliary.radialCutoff (m : ℕ) : RadialCutoff (radialProfile κ m) := by
  have hs : tsupport (radialProfile κ m) ⊆ tsupport κ := by
    refine closure_mono fun r hr => ?_
    rw [Function.mem_support] at hr ⊢
    refine fun h₀ => hr ?_
    rw [radialProfile,Auxiliary.power,h₀,mul_zero,Complex.ofReal_zero]
  refine ⟨Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow m).mul K.smooth),?_,fun r hr => ?_⟩
  · exact (isCompact_Icc (a := (1/4:ℝ)) (b := 4)).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans (K.support.trans Ioo_subset_Icc_self))
  · exact lt_trans (by norm_num) (K.support (hs hr)).1

include K in
/-- The multiplier `κ_m(2^{-j}|ξ|)` maps `L²` to data on the annulus of (E2), with norm at most
`4^m`. -/
theorem Auxiliary.dilated_bound (m j : ℕ) {F : Domain 3 → ℂ} (hF : MemLp F 2 volume) :
    Annular (dilated (radialProfile κ m) j F) ∧
      (∀ᵐ ξ, ‖ξ‖ ∉ Icc ((2:ℝ) ^ ((j:ℤ)-2)) (2 ^ ((j:ℤ)+2)) →
        dilated (radialProfile κ m) j F ξ = 0) ∧
      spectralNorm (dilated (radialProfile κ m) j F) ≤ ENNReal.ofReal (4 ^ m) * spectralNorm F := by
  have hR := K.radialCutoff m
  refine ⟨dilated_annular hR.smooth.continuous hR.compact hR.positive j hF,
    .of_forall fun ξ hξ => ?_,?_⟩
  · have hz : κ ((2:ℝ) ^ (-(j:ℤ)) * ‖ξ‖) = 0 := by
      refine K.zero fun hn => hξ ?_
      have hp : (0:ℝ) < 2 ^ j := by positivity
      rw [zpow_neg,zpow_natCast,← div_eq_inv_mul,mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp] at hn
      rw [zpow_sub₀ two_ne_zero,zpow_add₀ two_ne_zero,zpow_natCast]
      constructor
      · refine le_trans (le_of_eq ?_) hn.1.le
        norm_num
        ring
      · refine hn.2.le.trans (le_of_eq ?_)
        norm_num
        ring
    rw [dilated,radialProfile,Auxiliary.power,hz,mul_zero,Complex.ofReal_zero,zero_mul]
  · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun ξ => ?_) 2
    rw [dilated,norm_mul,radialProfile,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (K.power_bound m _) (norm_nonneg _)

include K in
/-- On the annulus `λ^m g = κ_m(2^{-j}λ) (2^{jm} g)`. -/
theorem Auxiliary.power_dilated (m j : ℕ) {f : Domain 3 → ℂ}
    (hs : ∀ᵐ ξ, ‖ξ‖ ∉ Icc ((2:ℝ)^j/2) (2*2^j) → f ξ = 0) :
    radialPower m f =ᵐ[volume] dilated (radialProfile κ m) j ((((2:ℝ)^j)^m : ℝ) • f) := by
  filter_upwards [hs] with ξ hξ
  rw [radialPower,dilated,Pi.smul_apply]
  by_cases hn : ‖ξ‖ ∈ Icc ((2:ℝ)^j/2) (2*2^j)
  · have hp : (0:ℝ) < 2 ^ j := by positivity
    have h₁ : κ ((2:ℝ) ^ (-(j:ℤ)) * ‖ξ‖) = 1 := by
      refine K.one _ ?_
      rw [zpow_neg,zpow_natCast,← div_eq_inv_mul,mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
      exact ⟨(by linarith [hn.1] : 1/2*2^j ≤ ‖ξ‖),hn.2⟩
    rw [radialProfile,Auxiliary.power,h₁,mul_one,zpow_neg,zpow_natCast,Complex.real_smul,
      ← mul_assoc,← Complex.ofReal_mul,← mul_pow,mul_right_comm,inv_mul_cancel₀ hp.ne',one_mul,
      Complex.ofReal_pow]
  · rw [hξ hn,smul_zero,mul_zero,mul_zero]

end Profile

/-- The constant `C_(m)` of the high frequencies. -/
def highConstant (CD CE Cb : ℝ≥0) (κ : ℝ → ℝ) (m : ℕ) : ℝ :=
  (3/2)^(1/4:ℝ) * Abstract.strichartzConstant *
    (2 * radialSize (radialProfile κ m) * CD)^(1/4:ℝ) * (4^m * CE:ℝ)^(1/2:ℝ) *
      (Cb:ℝ)^((m:ℝ)/2)

/-- The constant `L_m = 2^m C_{Em}`. -/
def sliceRate (CE : ℝ≥0) (m : ℕ) : ℝ := 2^m * CE

/-- The constant `P_m = (2C_b)^m (32π/3)^{1/2}`. -/
def pointRate (Cb : ℝ≥0) (m : ℕ) : ℝ := (2*Cb)^m * (32*π/3)^(1/2:ℝ)

/-- The constant `D_m = (3/2)^{1/4} (L_m P_m)^{1/2}`. -/
def lowConstant (CE Cb : ℝ≥0) (m : ℕ) : ℝ :=
  (3/2)^(1/4:ℝ) * (sliceRate CE m * pointRate Cb m)^(1/2:ℝ)

theorem sliceRate_nonneg (CE : ℝ≥0) (m : ℕ) : 0 ≤ sliceRate CE m := by
  unfold sliceRate
  positivity

theorem pointRate_nonneg (Cb : ℝ≥0) (m : ℕ) : 0 ≤ pointRate Cb m := by
  unfold pointRate
  positivity

theorem lowConstant_nonneg (CE Cb : ℝ≥0) (m : ℕ) : 0 ≤ lowConstant CE Cb m :=
  mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (sliceRate_nonneg CE m)
    (pointRate_nonneg Cb m)) _)

section Slab

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (h : Atoms.FramedSlab g J t a b o)
    {τ : ℝ} {u : M × Sphere → ℝ}

attribute [local instance] Atoms.FramedSlab.countable

include h in
omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem times_measure_le : volume J.carrier ≤ 1 := by
  rw [h.slab.interval,Real.volume_Icc]
  exact ENNReal.ofReal_le_one.mpr h.duration

/-- A uniform bound on the leaves bounds every mixed norm. -/
theorem mixedNorm_le {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {G : M → F} (hG : Measurable G) {p : ℝ≥0∞} (q : ℝ≥0∞) {c : ℝ≥0∞}
    (hc : ∀ s : J, leafNorm h p s G ≤ c) : mixedNorm h q p G ≤ c := by
  have hm := mixedNorm_inner h hG p
  have h₁ : ∀ᵐ s ∂volume.restrict J.carrier, ‖eLpNorm (fun x => ‖G x‖ₑ) p (h.slab.slab.slice
      (EuclideanSpace.basisFun (Fin 3) ℝ) s)‖ₑ ≤ c := by
    refine ae_restrict_of_forall_mem ?_ fun s hs => ?_
    · rw [h.slab.interval]
      exact measurableSet_Icc
    · rw [enorm_eq_self,hm.2 ⟨s,hs⟩]
      exact hc ⟨s,hs⟩
  refine (eLpNorm_le_of_ae_enorm_bound h₁).trans ?_
  rw [Measure.restrict_apply_univ,smul_eq_mul]
  exact mul_le_of_le_one_right' (ENNReal.rpow_le_one (times_measure_le h)
    (inv_nonneg.mpr ENNReal.toReal_nonneg))

/-- A uniform bound on the leaves bounds the norm over the slab, since `n ≤ 3/2`. -/
theorem spaceNorm_le_leaf {G : M → ℂ} (hG : Continuous G) {p : ℝ} (hp : 1 ≤ p) {c : ℝ≥0∞}
    (hc : ∀ s : J, leafNorm h (ENNReal.ofReal p) s G ≤ c) :
    spaceNorm h (ENNReal.ofReal p) G ≤ ENNReal.ofReal ((3/2)^(1/p)) * c := by
  refine (Energy.spaceNorm_le h hG (one_pos.trans_le hp)).trans ?_
  rw [← Energy.mixedNorm_eq h hG hp]
  exact mul_le_mul_right (mixedNorm_le h hG.measurable _ hc) _

/-- Interpolation between the square bound and the pointwise bound on one slice. -/
theorem leaf_interpolation {G : M → ℂ} (hG : Continuous G) {N : ℝ≥0∞} (hN : N ≠ ⊤) {P L : ℝ}
    (hP : 0 ≤ P) (hL : 0 ≤ L) (h₁ : ∀ x, ‖G x‖ₑ ≤ ENNReal.ofReal P * N) (s : J)
    (h₂ : leafNorm h 2 s G ≤ ENNReal.ofReal L * N) {r : ℝ} (hr : 2 ≤ r) :
    leafNorm h (ENNReal.ofReal r) s G ≤ ENNReal.ofReal (P^((r-2)/r) * L^(2/r)) * N := by
  have hr₀ : 0 < r := two_pos.trans_le hr
  have hn : 0 ≤ N.toReal := ENNReal.toReal_nonneg
  have he : N = ENNReal.ofReal N.toReal := (ENNReal.ofReal_toReal hN).symm
  have hf : MemLp (fun x : Leaf J t s => G x.val) 2 (h.slab.volume s) :=
    ⟨(hG.comp continuous_subtype_val).aestronglyMeasurable,
      h₂.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN.lt_top)⟩
  have hb := (Aggregation.bounded_lp hf (mul_nonneg hP hn) (.of_forall fun x => by
    have := h₁ x.val
    rw [he,← ENNReal.ofReal_mul hP,← ofReal_norm] at this
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hP hn)).mp this) hr).2
  refine (ENNReal.rpow_le_rpow_iff hr₀).mp ?_
  refine hb.trans ((mul_le_mul_right (pow_le_pow_left' h₂ 2) _).trans (le_of_eq ?_))
  have hc : 0 ≤ P^((r-2)/r) * L^(2/r) := by positivity
  rw [he,← ENNReal.ofReal_mul hL,← ENNReal.ofReal_mul hc,← ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hr₀.le,← ENNReal.ofReal_mul (by positivity),
    ← he]
  congr 1
  have e₁ : (P^((r-2)/r))^r = P^(r-2) := by
    rw [← Real.rpow_mul hP,div_mul_cancel₀ _ hr₀.ne']
  have e₂ : (L^(2/r))^r = L^2 := by
    rw [← Real.rpow_mul hL,div_mul_cancel₀ _ hr₀.ne',Real.rpow_two]
  have e₃ : N.toReal^r = N.toReal^(r-2) * N.toReal^2 := by
    conv_lhs => rw [← sub_add_cancel r 2]
    rw [Real.rpow_add_of_nonneg hn (by linarith) two_pos.le,Real.rpow_two]
  rw [Real.mul_rpow hP hn,Real.mul_rpow hc hn,
    Real.mul_rpow (x := P^((r-2)/r)) (y := L^(2/r)) (by positivity) (by positivity),e₁,e₂,e₃,
    mul_pow]
  ring

variable {A : M × Sphere → ℝ} (hA : Continuous A) {Cb : ℝ≥0} {m : ℕ}
    (hb : ∀ w, |A w| ≤ (Cb:ℝ)^m) {CE : ℝ≥0}

include hA hb

/-- The bound at high frequency for one amplitude. -/
theorem high_component (U : Phase A₄ g t τ u) {κ : ℝ → ℝ} (K : Auxiliary κ) {CD : ℝ≥0}
    (hD : Inputs.Disp t u CD) (j : ℕ)
    (hE : ∀ f, Annular f →
      (∀ᵐ ξ, ‖ξ‖ ∉ Icc ((2:ℝ) ^ ((j:ℤ)-2)) (2 ^ ((j:ℤ)+2)) → f ξ = 0) → ∀ s : J,
        leafNorm h 2 s (phaseIntegral u (fun x => (A x : ℂ)) f) ≤ CE * spectralNorm f)
    {f : Domain 3 → ℂ} (hf : MemLp f 2 volume)
    (hs : ∀ᵐ ξ, ‖ξ‖ ∉ Icc ((2:ℝ)^j/2) (2*2^j) → f ξ = 0) :
    spaceNorm h 4 (phaseIntegral u (fun x => (A x : ℂ)) (radialPower m f)) ≤
      ENNReal.ofReal (highConstant CD CE Cb κ m * ((2:ℝ)^j)^((m:ℝ)+1/2)) * spectralNorm f := by
  have hp : (0:ℝ) < 2 ^ j := by positivity
  have hc : Continuous fun x => (A x : ℂ) := Complex.continuous_ofReal.comp hA
  have hn : supNorm (fun x => (A x : ℂ)) ≤ ENNReal.ofReal ((Cb:ℝ)^m) :=
    (supNorm_le_iff (by positivity)).mpr fun w => by
      rw [Complex.norm_real]
      exact hb w
  have hF : MemLp ((((2:ℝ)^j)^m : ℝ) • f) 2 volume := hf.const_smul _
  have h₁ := (Energy.fourth_bound h U hD hc (hn.trans_lt ENNReal.ofReal_lt_top)
    (K.radialCutoff m) j (Ca := 4^m * CE) (fun s F hF => by
      obtain ⟨d₁,d₂,d₃⟩ := K.dilated_bound m j hF
      refine (hE _ d₁ d₂ s).trans ((mul_le_mul_right d₃ _).trans (le_of_eq ?_))
      rw [← mul_assoc,ENNReal.coe_mul,mul_comm (CE:ℝ≥0∞),ENNReal.ofReal_pow (by norm_num),
        ENNReal.coe_pow]
      norm_num) hF).2.2
  rw [phaseIntegral_congr (K.power_dilated m j hs)]
  refine h₁.trans ?_
  have h₂ : spectralNorm ((((2:ℝ)^j)^m : ℝ) • f) =
      ENNReal.ofReal (((2:ℝ)^j)^m) * spectralNorm f := by
    rw [spectralNorm,eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg (by positivity)]
    rfl
  have ht : (supNorm fun x => (A x : ℂ)).toReal ≤ (Cb:ℝ)^m :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hn
  have hcoe : (((4^m * CE : ℝ≥0)) : ℝ) = 4^m * CE := by push_cast; ring
  have h₃ := Energy.fourthCoefficient_nonneg CD (4^m * CE) (radialProfile κ m)
    (A := (supNorm fun x => (A x : ℂ)).toReal) ENNReal.toReal_nonneg j
  rw [h₂,← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg (by positivity) h₃)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h₄ : (supNorm fun x => (A x : ℂ)).toReal^(1/2:ℝ) ≤ (Cb:ℝ)^((m:ℝ)/2) := by
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg ht (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast,← Real.rpow_mul Cb.coe_nonneg]
    congr 1
    ring
  have h₅ : ((2:ℝ)^j)^((m:ℝ)+1/2) = 2^((j:ℝ)/2) * ((2:ℝ)^j)^m := by
    rw [Real.rpow_add hp,Real.rpow_natCast,mul_comm,← Real.rpow_natCast 2 j,
      ← Real.rpow_mul two_pos.le]
    congr 2
    ring
  have hr : 0 ≤ radialSize (radialProfile κ m) :=
    le_max_of_le_left (integral_nonneg fun r => abs_nonneg _)
  have h₆ : 0 ≤ (3/2:ℝ)^(1/4:ℝ) * Abstract.strichartzConstant *
      (2 * radialSize (radialProfile κ m) * CD)^(1/4:ℝ) * (4^m * CE:ℝ)^(1/2:ℝ) := by
    have := Abstract.strichartzConstant_pos.le
    positivity
  rw [Energy.fourthCoefficient,hcoe,highConstant,h₅]
  calc _ = ((3/2:ℝ)^(1/4:ℝ) * Abstract.strichartzConstant *
        (2 * radialSize (radialProfile κ m) * CD)^(1/4:ℝ) * (4^m * CE:ℝ)^(1/2:ℝ)) *
          (supNorm fun x => (A x : ℂ)).toReal^(1/2:ℝ) * (2^((j:ℝ)/2) * ((2:ℝ)^j)^m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ h₆) (by positivity)

/-- The bounds on the slices at low frequency for one amplitude. -/
theorem low_slices (hu : Continuous u) {μ : ℝ} (hμ : 0 < μ) {f : Domain 3 → ℂ}
    (hf : MemLp f 2 volume) (hs : ∀ᵐ ξ, ‖ξ‖ ∉ Icc (μ/2) (2*μ) → f ξ = 0) (s : J)
    (hE : leafNorm h 2 s (phaseIntegral u (fun x => (A x : ℂ)) (radialPower m f)) ≤
      ENNReal.ofReal (sliceRate CE m * μ) * spectralNorm f) {r : ℝ} (hr : 2 ≤ r) :
    leafNorm h (ENNReal.ofReal r) s (phaseIntegral u (fun x => (A x : ℂ)) (radialPower m f)) ≤
      ENNReal.ofReal ((pointRate Cb m)^((r-2)/r) * (sliceRate CE m)^(2/r) *
        μ^(((m:ℝ)+3/2)*((r-2)/r)+2/r)) * spectralNorm f := by
  have hc : Continuous fun x => (A x : ℂ) := Complex.continuous_ofReal.comp hA
  have hG := phaseIntegral_continuous hu hc (radialPower_annular hμ hf hs m).1.integrable
  have h₁ (x : M) : ‖phaseIntegral u (fun x => (A x : ℂ)) (radialPower m f) x‖ₑ ≤
      ENNReal.ofReal (pointRate Cb m * μ^((m:ℝ)+3/2)) * spectralNorm f := by
    refine (annular_pointwise hμ hf hs m (K := (Cb:ℝ)^m) fun θ => by
      rw [Complex.norm_real]
      exact hb (x,θ)).trans_eq ?_
    rw [pointRate,mul_pow]
    congr 2
    ring
  have hP := pointRate_nonneg Cb m
  have hL := sliceRate_nonneg CE m
  refine (leaf_interpolation h hG hf.2.ne (mul_nonneg hP (by positivity)) (mul_nonneg hL hμ.le)
    h₁ s hE hr).trans_eq ?_
  congr 2
  rw [Real.mul_rpow hP (by positivity),Real.mul_rpow hL hμ.le,← Real.rpow_mul hμ.le,
    Real.rpow_add hμ]
  ring

/-- The bound at low frequency for one amplitude. -/
theorem low_component (hu : Continuous u) {μ : ℝ} (hμ : 0 < μ) {f : Domain 3 → ℂ}
    (hf : MemLp f 2 volume) (hs : ∀ᵐ ξ, ‖ξ‖ ∉ Icc (μ/2) (2*μ) → f ξ = 0)
    (hE : ∀ s : J, leafNorm h 2 s (phaseIntegral u (fun x => (A x : ℂ)) (radialPower m f)) ≤
      ENNReal.ofReal (sliceRate CE m * μ) * spectralNorm f) :
    spaceNorm h 4 (phaseIntegral u (fun x => (A x : ℂ)) (radialPower m f)) ≤
      ENNReal.ofReal (lowConstant CE Cb m * μ^(((m:ℝ)+5/2)/2)) * spectralNorm f := by
  have hc : Continuous fun x => (A x : ℂ) := Complex.continuous_ofReal.comp hA
  have hG := phaseIntegral_continuous hu hc (radialPower_annular hμ hf hs m).1.integrable
  have h₁ := spaceNorm_le_leaf h hG (p := 4) (by norm_num) fun s =>
    low_slices h hA hb hu hμ hf hs s (hE s) (r := 4) (by norm_num)
  rw [ENNReal.ofReal_ofNat] at h₁
  refine h₁.trans_eq ?_
  have hP := pointRate_nonneg Cb m
  have hL := sliceRate_nonneg CE m
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have e₁ : ((m:ℝ)+3/2)*((4-2)/4)+2/4 = ((m:ℝ)+5/2)/2 := by ring
  have e₂ : ((4-2)/4:ℝ) = 1/2 := by norm_num
  have e₃ : (2/4:ℝ) = 1/2 := by norm_num
  rw [e₁,e₂,e₃,lowConstant,Real.mul_rpow hL hP]
  ring

end Slab
end Curvature.Strichartz
