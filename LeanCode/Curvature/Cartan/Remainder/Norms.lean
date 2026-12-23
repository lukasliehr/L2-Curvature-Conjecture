import Curvature.Analysis.Lorentz.Product
import Curvature.Recovery.TimeNorms
import Curvature.Sequence.Holder

/-!
# Norm and superlevel estimates

Lemma `st:fm186-1:norms`. Only the measurable magnitudes of the fields are used, so that the factors
may have different values and an extended magnitude is its own field. All the norms take values in
`[0,∞]`, where Hölder's inequality and the interpolation hold without any finiteness assumption. The
weak norm is the strict superlevel norm `sup λ μ{|u| > λ}^(1/3)` of the reference slab. The
superlevel set of a finite sum lies in the union of the superlevel sets of its terms at the level
`λ/N`, which gives the factor `N`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Cartan.Remainder

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-! ### Products -/

/-- **Hölder's inequality with several factors.** The magnitude of `v` is bounded by the product of
the magnitudes of the `u i`, and `1/p = ∑ 1/q_i` with `p, q_i ∈ [0,∞]`. -/
theorem holder_fields {ι G : Type*} {F : ι → Type*} [ENorm G] [∀ i, ENorm (F i)] (s : Finset ι)
    {v : X → G} {u : ∀ i, X → F i} (hu : ∀ i ∈ s, AEMeasurable (fun x => ‖u i x‖ₑ) μ)
    (h : ∀ᵐ x ∂μ, ‖v x‖ₑ ≤ ∏ i ∈ s, ‖u i x‖ₑ) {p : ℝ≥0∞} {q : ι → ℝ≥0∞}
    (hq : ∑ i ∈ s, (q i)⁻¹ = p⁻¹) : eLpNorm v p μ ≤ ∏ i ∈ s, eLpNorm (u i) (q i) μ := by
  refine (eLpNorm_mono_enorm_ae (g := fun x => ∏ i ∈ s, ‖u i x‖ₑ) (h.mono fun x hx =>
    hx.trans_eq (enorm_eq_self _).symm)).trans ((Recovery.extended_finite_product s hu hq).trans_eq
      (Finset.prod_congr rfl fun i _ => eLpNorm_enorm (u i)))

/-! ### Interpolation -/

/-- **Interpolation.** At `θ = 0` and at `θ = 1` one factor on the right is a power with the
exponent zero, which is one, so the right side is the norm at `p₀` or at `p₁`. -/
theorem interpolation_real {G : Type*} [NormedAddCommGroup G] {u : X → G}
    (hu : Measurable fun x => ‖u x‖) {p₀ p₁ p θ : ℝ} (h₀ : 1 ≤ p₀) (h₁ : 1 ≤ p₁)
    (hθ : θ ∈ Icc (0:ℝ) 1) (he : 1 / p = (1 - θ) / p₀ + θ / p₁) :
    eLpNorm u (ENNReal.ofReal p) μ ≤
      eLpNorm u (ENNReal.ofReal p₀) μ ^ (1 - θ) * eLpNorm u (ENNReal.ofReal p₁) μ ^ θ := by
  have q₀ := zero_lt_one.trans_le h₀
  have q₁ := zero_lt_one.trans_le h₁
  have hs := sub_nonneg.mpr hθ.2
  have hp : 0 < p := by
    refine one_div_pos.mp ?_
    rw [he]
    rcases hθ.1.eq_or_lt with rfl | hθ₀
    · positivity
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  refine Sequence.interpolation hu hθ ?_
  rw [← ENNReal.ofReal_div_of_pos q₀,← ENNReal.ofReal_div_of_pos q₁,
    ← ENNReal.ofReal_add (by positivity) (div_nonneg hθ.1 q₁.le),← he,one_div,
    ENNReal.ofReal_inv_of_pos hp]

/-- The reading of the interpolation inequality at the two endpoints. -/
theorem interpolation_ends (a b : ℝ≥0∞) :
    a ^ (1 - (0:ℝ)) * b ^ (0:ℝ) = a ∧ a ^ (1 - (1:ℝ)) * b ^ (1:ℝ) = b := by
  simp

/-! ### Superlevel sets -/

section Superlevels

variable {G : Type*} [SeminormedAddCommGroup G] {u : X → G}

/-- **Chebyshev's inequality** for the strict superlevel sets, `1 ≤ p < ∞`. -/
theorem superlevel_le (hu : Measurable fun x => ‖u x‖ₑ) {p : ℝ} (hp : 1 ≤ p) {l : ℝ} (hl : 0 < l) :
    μ {x | l < ‖u x‖} ≤ ENNReal.ofReal (l ^ (-p)) * eLpNorm u (ENNReal.ofReal p) μ ^ p := by
  have hp₀ := zero_lt_one.trans_le hp
  have h := (Lorentz.distribution_le_weak μ u hp₀ hl).trans (Lorentz.weak_le_eLpNorm μ hu hp₀)
  have h₂ := ENNReal.rpow_le_rpow h hp₀.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,← ENNReal.rpow_mul,one_div,inv_mul_cancel₀ hp₀.ne',
    ENNReal.rpow_one,ENNReal.ofReal_rpow_of_pos hl] at h₂
  have h₃ := mul_le_mul_right h₂ (ENNReal.ofReal (l ^ (-p)))
  rwa [← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _),← Real.rpow_add hl,
    neg_add_cancel,Real.rpow_zero,ENNReal.ofReal_one,one_mul] at h₃

/-- The weak norm of the reference slab, `‖u‖_{3,∞} = sup λ μ{|u| > λ}^(1/3)`. -/
theorem weak_three_eq (u : X → G) : Lorentz.weak μ u 3 =
    ⨆ (l : ℝ) (_ : 0 < l), ENNReal.ofReal l * μ {x | l < ‖u x‖} ^ (1/3:ℝ) :=
  Lorentz.weak_eq_distribution μ u (by norm_num)

/-- `‖u‖_{3,∞} ≤ ‖u‖₃`. -/
theorem weak_three_le_strong (hu : Measurable fun x => ‖u x‖ₑ) :
    Lorentz.weak μ u 3 ≤ eLpNorm u 3 μ := Lorentz.weak_three_le μ hu

end Superlevels

/-! ### Finite sums -/

/-- The third root is subadditive on `[0,∞]`. -/
theorem root_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) :
    (∑ i ∈ s, x i) ^ (1/3:ℝ) ≤ ∑ i ∈ s, x i ^ (1/3:ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans
      (add_le_add_right ih _)

/-- The finite sum in the weak norm for a field whose magnitude is bounded by a sum of magnitudes.
The terms may have different values, and no measurability is needed. -/
theorem weak_le_sum {ι G : Type*} [Fintype ι] {F : ι → Type*} [NNNorm G] [∀ i, NNNorm (F i)]
    {v : X → G} {u : ∀ i, X → F i} (h : ∀ᵐ x ∂μ, ‖v x‖₊ ≤ ∑ i, ‖u i x‖₊) :
    Lorentz.weak μ v 3 ≤ Fintype.card ι * ∑ i, Lorentz.weak μ (u i) 3 := by
  rw [Lorentz.weak_eq_distribution μ v (by norm_num)]
  refine iSup₂_le fun l hl => ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h₀ : Lorentz.distribution μ v l = 0 := by
      refine measure_mono_null (t := {x | ¬‖v x‖₊ ≤ ∑ i, ‖u i x‖₊}) (fun x hx => ?_) (ae_iff.mp h)
      rw [mem_setOf_eq,Finset.univ_eq_empty,Finset.sum_empty,not_le]
      exact NNReal.coe_pos.mp (hl.trans hx)
    rw [h₀,ENNReal.zero_rpow_of_pos (by norm_num),mul_zero]
    exact zero_le
  have hN : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hs : Lorentz.distribution μ v l ≤
      ∑ i, Lorentz.distribution μ (u i) (l / Fintype.card ι) := by
    refine (measure_mono_ae (t := ⋃ i ∈ (Finset.univ : Finset ι),
      {x | l / Fintype.card ι < (‖u i x‖₊ : ℝ)}) ?_).trans (measure_biUnion_finset_le _ _)
    filter_upwards [h] with x hx hv
    by_contra hn
    have hn' (i : ι) : (‖u i x‖₊ : ℝ) ≤ l / Fintype.card ι := not_lt.mp fun hi =>
      hn (mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ i)) hi)
    have h₁ : (∑ i, (‖u i x‖₊ : ℝ)) ≤ l := (Finset.sum_le_sum fun i _ => hn' i).trans_eq (by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hN.ne'])
    have h₂ : (‖v x‖₊ : ℝ) ≤ ∑ i, (‖u i x‖₊ : ℝ) := by exact_mod_cast hx
    exact absurd (show l < (‖v x‖₊ : ℝ) from hv) (not_lt.mpr (h₂.trans h₁))
  have he : ENNReal.ofReal l = Fintype.card ι * ENNReal.ofReal (l / Fintype.card ι) := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hN.le,mul_div_cancel₀ _ hN.ne']
  calc
    _ ≤ ENNReal.ofReal l *
        ∑ i, Lorentz.distribution μ (u i) (l / Fintype.card ι) ^ (1/3:ℝ) :=
      mul_le_mul_right ((ENNReal.rpow_le_rpow hs (by norm_num)).trans (root_sum_le _ _)) _
    _ = Fintype.card ι * ∑ i, ENNReal.ofReal (l / Fintype.card ι) *
        Lorentz.distribution μ (u i) (l / Fintype.card ι) ^ (1/3:ℝ) := by
      rw [he,mul_assoc,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum fun i _ =>
      Lorentz.distribution_le_weak μ (u i) (by norm_num) (div_pos hl hN)) _

/-- **The finite sum in the weak norm.** For `N` fields of the same type
`‖∑ u_j‖_{3,∞} ≤ N ∑ ‖u_j‖_{3,∞}`. Finite real or complex arrays are the case of a Euclidean space
of components. -/
theorem weak_sum_le {G : Type*} [SeminormedAddCommGroup G] {N : ℕ} (u : Fin N → X → G) :
    Lorentz.weak μ (fun x => ∑ j, u j x) 3 ≤ N * ∑ j, Lorentz.weak μ (u j) 3 := by
  have h := weak_le_sum (μ := μ) (v := fun x => ∑ j, u j x) (u := u)
    (.of_forall fun x => nnnorm_sum_le _ _)
  rwa [Fintype.card_fin] at h

/-- The weak norm of a multiple of a magnitude. -/
theorem weak_mul_le {c : ℝ≥0} {m : X → ℝ≥0} :
    Lorentz.weak μ (fun x => c * m x) 3 = c * Lorentz.weak μ m 3 := by
  have h : ∀ᵐ x ∂μ, ‖c * m x‖₊ = ‖((c:ℝ) • fun x => (m x : ℝ)) x‖₊ :=
    .of_forall fun x => NNReal.eq (by simp)
  have h' : ∀ᵐ x ∂μ, ‖(m x : ℝ)‖₊ = ‖m x‖₊ := .of_forall fun x => NNReal.eq (by simp)
  rw [Lorentz.weak_congr h,Lorentz.weak,Lorentz.weak,ENNReal.mul_iSup]
  refine iSup_congr fun t => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ => ?_
  rw [Lorentz.rearrangement_smul,NNReal.norm_eq,ENNReal.ofReal_coe_nnreal,
    Lorentz.rearrangement_congr h']
  exact mul_left_comm _ _ _

end Curvature.Cartan.Remainder
