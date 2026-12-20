import Curvature.Weighted.Basic

/-!
# Weighted spaces and membership at infinity

Definition 5.8, `st:weighted:spaces`. The finite multi-index sum is used
for the integer Sobolev norms on open sets and on the whole space.
All sizes are extended and are independent of representatives when
the requisite local derivatives exist.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions

noncomputable section

namespace Curvature.Weighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {s : ℕ} {δ : ℝ} {f g : X → E}

def weightedPartial (Ω : Region) (δ : ℝ) (α : Index) (f : X → E) (x : X) :=
  factor δ α x • derivative Ω α f x

def normSq (Ω : Region) (s : ℕ) (δ : ℝ) (f : X → E) : ℝ≥0∞ :=
  ∑ α : JetIndex s, eLpNorm (weightedPartial Ω δ α.val f) 2 (vol Ω) ^ 2

def weightedNorm (Ω : Region) (s : ℕ) (δ : ℝ) (f : X → E) :=
  normSq Ω s δ f ^ (1 / 2 : ℝ)

def unweightedSq (Ω : Region) (s : ℕ) (f : X → E) : ℝ≥0∞ :=
  ∑ α : JetIndex s, eLpNorm (derivative Ω α.val f) 2 (vol Ω) ^ 2

def unweightedNorm (Ω : Region) (s : ℕ) (f : X → E) :=
  unweightedSq Ω s f ^ (1 / 2 : ℝ)

def MemSobolev (Ω : Region) (s : ℕ) (f : X → E) : Prop :=
  LocalSobolev Ω s f ∧ unweightedNorm Ω s f < ⊤

def MemWeighted (Ω : Region) (s : ℕ) (δ : ℝ) (f : X → E) : Prop :=
  LocalSobolev Ω s f ∧ weightedNorm Ω s δ f < ⊤

abbrev MemL2Weight (Ω : Region) (δ : ℝ) (f : X → E) := MemWeighted Ω 0 δ f

def support (Ω : Region) (f : X → E) := Sobolev.essSupport volume Ω f

omit [NormedSpace ℝ E] in
theorem support_congr (he : f =ᵐ[vol Ω] g) : support Ω f = support Ω g :=
  Sobolev.essSupport_congr he

omit [NormedSpace ℝ E] in
theorem zero_off_support (Ω : Region) (f : X → E) :
    f =ᵐ[volume.restrict ((Ω : Set X) \ support Ω f)] 0 :=
  Sobolev.ae_zero_off_essSupport

theorem weightedNorm_sq (Ω : Region) (s : ℕ) (δ : ℝ) (f : X → E) :
    weightedNorm Ω s δ f ^ 2 = normSq Ω s δ f := by
  rw [weightedNorm, one_div, ← ENNReal.rpow_two, ENNReal.rpow_inv_rpow two_ne_zero]

theorem unweightedNorm_sq (Ω : Region) (s : ℕ) (f : X → E) :
    unweightedNorm Ω s f ^ 2 = unweightedSq Ω s f := by
  rw [unweightedNorm, one_div, ← ENNReal.rpow_two, ENNReal.rpow_inv_rpow two_ne_zero]

omit [NormedSpace ℝ E] in
theorem eLpNorm_two_sq (Ω : Region) (f : X → E) :
    eLpNorm f 2 (vol Ω) ^ 2 = ∫⁻ x in (Ω : Set X), ‖f x‖ₑ ^ 2 := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := vol Ω) (p := 2) two_ne_zero

theorem unweightedSq_eq_integral (Ω : Region) (s : ℕ) (f : X → E) :
    unweightedSq Ω s f =
      ∑ α : JetIndex s, ∫⁻ x in (Ω : Set X), ‖derivative Ω α.val f x‖ₑ ^ 2 :=
  Finset.sum_congr rfl fun _ _ => eLpNorm_two_sq _ _

theorem normSq_eq_integral (Ω : Region) (s : ℕ) (δ : ℝ) (f : X → E) :
    normSq Ω s δ f =
      ∑ α : JetIndex s, ∫⁻ x in (Ω : Set X),
        ENNReal.ofReal (weight x ^ (2 * exponent δ α.val)) * ‖derivative Ω α.val f x‖ₑ ^ 2 := by
  apply Finset.sum_congr rfl
  intro α _
  rw [eLpNorm_two_sq]
  apply lintegral_congr
  intro x
  rw [weightedPartial, ← ofReal_norm, norm_smul, Real.norm_of_nonneg (factor_pos _ _ _).le,
    ENNReal.ofReal_mul (factor_pos _ _ _).le, ofReal_norm, mul_pow, ← factor_sq,
    ENNReal.ofReal_pow (factor_pos _ _ _).le]

theorem weightedNorm_zero (Ω : Region) (δ : ℝ) (f : X → E) :
    weightedNorm Ω 0 δ f = eLpNorm (fun x => factor δ 0 x • f x) 2 (vol Ω) := by
  have he : normSq Ω 0 δ f = eLpNorm (fun x => factor δ 0 x • f x) 2 (vol Ω) ^ 2 := by
    rw [normSq, Finset.sum_eq_single (zeroIndex 0)]
    · rw [zeroIndex_val]
      unfold weightedPartial
      rw [derivative_zero]
    · exact fun a _ ha => (ha (jetIndex_zero a)).elim
    · simp
  rw [weightedNorm, he, ← ENNReal.rpow_two, one_div, ENNReal.rpow_rpow_inv two_ne_zero]

theorem weightedNorm_finite_iff :
    weightedNorm Ω s δ f < ⊤ ↔
      ∀ α : JetIndex s, eLpNorm (weightedPartial Ω δ α.val f) 2 (vol Ω) < ⊤ := by
  rw [weightedNorm, ENNReal.rpow_lt_top_iff_of_pos (by positivity), normSq, ENNReal.sum_lt_top]
  simp [ENNReal.pow_lt_top_iff]

theorem unweightedNorm_finite_iff :
    unweightedNorm Ω s f < ⊤ ↔
      ∀ α : JetIndex s, eLpNorm (derivative Ω α.val f) 2 (vol Ω) < ⊤ := by
  rw [unweightedNorm, ENNReal.rpow_lt_top_iff_of_pos (by positivity), unweightedSq,
    ENNReal.sum_lt_top]
  simp [ENNReal.pow_lt_top_iff]

def ExteriorCutoff (a b : ℝ) (η : X → ℝ) : Prop :=
  ContDiff ℝ (∞ : ℕ∞ω) η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
  (∀ x, ‖x‖ ≤ a → η x = 0) ∧ ∀ x, b < ‖x‖ → η x = 1

theorem exterior_cutoff {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ExteriorCutoff a b (outward a b 0) := by
  refine ⟨?_, outward_range a b 0, fun x hx => outward_zero ha hab (by simpa using hx),
    fun x hx => outward_one ha hab (by simpa using hx.le)⟩
  exact outward_smooth a b 0

def MemNearInfinity (R : ℝ) (s : ℕ) (δ : ℝ) (f : X → E) : Prop :=
  0 < R ∧ LocalSobolev (exterior R) s f ∧
    ∃ a b η, R < a ∧ a < b ∧ ExteriorCutoff a b η ∧
      MemWeighted ⊤ s δ ((exterior R : Set X).indicator (fun x => η x • f x))

variable [CompleteSpace E]

theorem LocalSobolev.weighted_measurable (h : LocalSobolev Ω s f) (α : JetIndex s) :
    AEStronglyMeasurable (weightedPartial Ω δ α.val f) (vol Ω) :=
  (factor_smooth δ α.val).continuous.aestronglyMeasurable.smul
    (h.derivative_local α).aestronglyMeasurable

theorem MemWeighted.partial_mem (h : MemWeighted Ω s δ f) (α : JetIndex s) :
    MemLp (weightedPartial Ω δ α.val f) 2 (vol Ω) :=
  ⟨h.1.weighted_measurable α, weightedNorm_finite_iff.mp h.2 α⟩

theorem LocalSobolev.weightedPartial_congr (h : LocalSobolev Ω s f)
    (he : f =ᵐ[vol Ω] g) (α : JetIndex s) :
    weightedPartial Ω δ α.val f =ᵐ[vol Ω] weightedPartial Ω δ α.val g := by
  filter_upwards [h.derivative_congr he α] with x hx
  simp only [weightedPartial, hx]

theorem LocalSobolev.norm_congr (h : LocalSobolev Ω s f) (he : f =ᵐ[vol Ω] g) :
    weightedNorm Ω s δ f = weightedNorm Ω s δ g := by
  unfold weightedNorm normSq
  exact congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl fun α _ => congrArg (· ^ 2)
    (eLpNorm_congr_ae (h.weightedPartial_congr he α)))

theorem LocalSobolev.unweighted_congr (h : LocalSobolev Ω s f) (he : f =ᵐ[vol Ω] g) :
    unweightedNorm Ω s f = unweightedNorm Ω s g := by
  unfold unweightedNorm unweightedSq
  exact congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl fun α _ => congrArg (· ^ 2)
    (eLpNorm_congr_ae (h.derivative_congr he α)))

theorem MemWeighted.congr (h : MemWeighted Ω s δ f) (he : f =ᵐ[vol Ω] g) :
    MemWeighted Ω s δ g :=
  ⟨h.1.congr he, (h.1.norm_congr he).symm.trans_lt h.2⟩

theorem MemSobolev.congr (h : MemSobolev Ω s f) (he : f =ᵐ[vol Ω] g) :
    MemSobolev Ω s g :=
  ⟨h.1.congr he, (h.1.unweighted_congr he).symm.trans_lt h.2⟩

end Curvature.Weighted
