import Curvature.AngularCutoff.Norms
import Curvature.Strategy.Schematic

/-!
# Products, sums and interpolation of lengths

Lemmas `st:xb-180:length-norms`, `st:xb-175:product-interpolation` and `st:fd178-1:sum`.
All norms are extended seminorms of pointwise lengths, so an infinite exponent uses the
essential supremum. The length of a finite real array is its Euclidean square sum
`DivCurl.arrayNorm`. Each bound is first proved for the extended seminorms. The real values
are taken after finiteness.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Recovery

open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_eq)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-! ### Two factors and interpolation -/

section Lengths

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {p q r : ℝ≥0∞}

/-- Hölder's inequality for the product of two lengths, with the bounds of the extended and of
the real norms. The reciprocal relation includes every endpoint. -/
theorem length_product {u : X → E} {v : X → F} (h : r⁻¹ = p⁻¹ + q⁻¹) (hu : MemLp u p μ)
    (hv : MemLp v q μ) :
    MemLp (fun x => ‖u x‖ * ‖v x‖) r μ ∧
    eLpNorm (fun x => ‖u x‖ * ‖v x‖) r μ ≤ eLpNorm u p μ * eLpNorm v q μ ∧
    (eLpNorm (fun x => ‖u x‖ * ‖v x‖) r μ).toReal ≤
      (eLpNorm u p μ).toReal * (eLpNorm v q μ).toReal := by
  obtain ⟨hm,hb,_⟩ := holder_norm_mul_norm h.symm hu hv
  refine ⟨hm,hb,?_⟩
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hu.2.ne hv.2.ne) hb

/-- Interpolation between two finite norms. -/
theorem length_interpolation {w : X → E} {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (h : p⁻¹ = ENNReal.ofReal θ / r + ENNReal.ofReal (1 - θ) / q) (hr : MemLp w r μ)
    (hq : MemLp w q μ) :
    MemLp w p μ ∧ eLpNorm w p μ ≤ eLpNorm w r μ ^ θ * eLpNorm w q μ ^ (1 - θ) ∧
    (eLpNorm w p μ).toReal ≤ (eLpNorm w r μ).toReal ^ θ * (eLpNorm w q μ).toReal ^ (1 - θ) := by
  obtain ⟨hm,hb,_⟩ := AngularCutoff.Norms.interpolation (Ioo_subset_Icc_self hθ) h.symm hr.1
    hr.2 hq.2
  refine ⟨hm,?_,hb⟩
  have ht : eLpNorm w r μ ^ θ * eLpNorm w q μ ^ (1 - θ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ.1.le hr.2.ne)
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ.2.le) hq.2.ne)
  rw [← ENNReal.toReal_le_toReal hm.2.ne ht,ENNReal.toReal_mul,← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow]
  exact hb

end Lengths

/-! ### Finite sums and domination -/

section Sums

variable {W : Type*} [NormedAddCommGroup W] {n : Type*} [Fintype n] {p : ℝ≥0∞}

/-- A map dominated by a finite sum has at most the sum of the norms. The extended inequality
does not use finiteness. -/
theorem extended_sum (hp : 1 ≤ p) {f : X → W} {a : n → X → ℝ}
    (ha : ∀ i, AEStronglyMeasurable (a i) μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ∑ i, a i x) :
    eLpNorm f p μ ≤ ∑ i, eLpNorm (a i) p μ := by
  refine (eLpNorm_mono_ae_real h).trans ?_
  have he : (fun x => ∑ i, a i x) = ∑ i, a i := by
    funext x
    exact (Finset.sum_apply x _ _).symm
  rw [he]
  exact eLpNorm_sum_le (fun i _ => ha i) hp

/-- Lemma `st:fd178-1:sum`: a finite sum of finite norms bounds a dominated map. -/
theorem finite_sum (hp : 1 ≤ p) {f : X → W} (hf : AEStronglyMeasurable f μ) {a : n → X → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ∑ i, a i x) :
    MemLp f p μ ∧ (eLpNorm f p μ).toReal ≤ ∑ i, (eLpNorm (a i) p μ).toReal := by
  have hb := extended_sum hp (fun i => (ha i).1) h
  have ht : ∑ i, eLpNorm (a i) p μ ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => (ha i).2.ne
  refine ⟨⟨hf,hb.trans_lt ht.lt_top⟩,?_⟩
  rw [← ENNReal.toReal_sum fun i _ => (ha i).2.ne]
  exact ENNReal.toReal_mono ht hb

end Sums

/-! ### Products of arrays -/

section Arrays

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)] {U : ∀ i, X → κ i → ℝ}
  {p : ℝ≥0∞} {q : ι → ℝ≥0∞}

theorem measurable_length {o : Type*} [Fintype o] {V : X → o → ℝ} (h : Measurable V) :
    Measurable fun x => arrayNorm (V x) :=
  (Finset.measurable_sum _ fun a _ => ((measurable_pi_apply a).comp h).pow_const 2).sqrt

/-- Extended Hölder inequality for the lengths of a nonempty finite family of arrays. -/
theorem extended_products [Nonempty ι] (hp : p⁻¹ = ∑ i, (q i)⁻¹) (hU : ∀ i, Measurable (U i)) :
    eLpNorm (fun x => ∏ i, arrayNorm (U i x)) p μ ≤
      ∏ i, eLpNorm (fun x => arrayNorm (U i x)) (q i) μ :=
  eLpNorm_finset_prod_le Finset.univ_nonempty hp.symm fun i _ =>
    (measurable_length (hU i)).aestronglyMeasurable

/-- The product of the lengths of finitely many arrays with finite norms. -/
theorem length_products [Nonempty ι] (hp : p⁻¹ = ∑ i, (q i)⁻¹) (hU : ∀ i, Measurable (U i))
    (hf : ∀ i, eLpNorm (fun x => arrayNorm (U i x)) (q i) μ < ⊤) :
    eLpNorm (fun x => ∏ i, arrayNorm (U i x)) p μ < ⊤ ∧
    (eLpNorm (fun x => ∏ i, arrayNorm (U i x)) p μ).toReal ≤
      ∏ i, (eLpNorm (fun x => arrayNorm (U i x)) (q i) μ).toReal := by
  have hb := extended_products (μ := μ) hp hU
  have ht := ENNReal.prod_lt_top (s := Finset.univ) fun i _ => hf i
  refine ⟨hb.trans_lt ht,?_⟩
  rw [← ENNReal.toReal_prod]
  exact ENNReal.toReal_mono ht.ne hb

variable {o : Type*} [Fintype o] {τ : o → Type*} [∀ b, Fintype (τ b)]

/-- An output array whose entries are fixed finite sums of products of one entry of each
factor. The term `ν` of the entry `b` has the coefficient `c b ν` and selects the entries
`e b ν`. -/
def combination (c : ∀ b, τ b → ℝ) (e : ∀ b, τ b → ∀ i, κ i) (U : ∀ i, κ i → ℝ) (b : o) : ℝ :=
  ∑ ν, c b ν * ∏ i, U i (e b ν i)

/-- The sum of the absolute coefficients over all output entries and product terms. -/
def coefficients (c : ∀ b, τ b → ℝ) : ℝ := ∑ b, ∑ ν, |c b ν|

theorem coefficients_nonneg (c : ∀ b, τ b → ℝ) : 0 ≤ coefficients c :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The pointwise bound of the output array. -/
theorem combination_le (c : ∀ b, τ b → ℝ) (e : ∀ b, τ b → ∀ i, κ i) (U : ∀ i, κ i → ℝ) :
    arrayNorm (combination c e U) ≤ coefficients c * ∏ i, arrayNorm (U i) := by
  refine (Strategy.norm_le_sum _).trans ?_
  rw [coefficients,Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [abs_mul,Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    fun i _ => Strategy.entry_le_norm (U i) (e b ν i)) (abs_nonneg _)

/-- The extended norm of the output array. -/
theorem extended_combination [Nonempty ι] (hp : p⁻¹ = ∑ i, (q i)⁻¹)
    (hU : ∀ i, Measurable (U i)) (c : ∀ b, τ b → ℝ) (e : ∀ b, τ b → ∀ i, κ i) :
    eLpNorm (fun x => arrayNorm (combination c e fun i => U i x)) p μ ≤
      ENNReal.ofReal (coefficients c) *
        ∏ i, eLpNorm (fun x => arrayNorm (U i x)) (q i) μ := by
  have h : ∀ᵐ x ∂μ, ‖arrayNorm (combination c e fun i => U i x)‖ ≤
      ((coefficients c) • fun x => ∏ i, arrayNorm (U i x)) x := .of_forall fun x => by
    rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
    exact combination_le c e _
  refine (eLpNorm_mono_ae_real h).trans ?_
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (coefficients_nonneg c)]
  gcongr
  exact extended_products hp hU

/-- The bound of an output array by the absolute coefficient sum times the product of the
norms of the factors. The left norm is finite. -/
theorem combination_bound [Nonempty ι] (hp : p⁻¹ = ∑ i, (q i)⁻¹) (hU : ∀ i, Measurable (U i))
    (hf : ∀ i, eLpNorm (fun x => arrayNorm (U i x)) (q i) μ < ⊤) (c : ∀ b, τ b → ℝ)
    (e : ∀ b, τ b → ∀ i, κ i) :
    eLpNorm (fun x => arrayNorm (combination c e fun i => U i x)) p μ < ⊤ ∧
    (eLpNorm (fun x => arrayNorm (combination c e fun i => U i x)) p μ).toReal ≤
      coefficients c * ∏ i, (eLpNorm (fun x => arrayNorm (U i x)) (q i) μ).toReal := by
  have hb := extended_combination (μ := μ) hp hU c e
  have ht := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := coefficients c))
    (ENNReal.prod_lt_top (s := Finset.univ) fun i _ => hf i)
  refine ⟨hb.trans_lt ht,?_⟩
  refine (ENNReal.toReal_mono ht.ne hb).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (coefficients_nonneg c),ENNReal.toReal_prod]

/-- The signed product of real scalar functions, with constant one. -/
theorem scalar_products [Nonempty ι] {u : ι → X → ℝ} (hp : p⁻¹ = ∑ i, (q i)⁻¹)
    (hu : ∀ i, Measurable (u i)) (hf : ∀ i, eLpNorm (u i) (q i) μ < ⊤) :
    eLpNorm (fun x => ∏ i, u i x) p μ < ⊤ ∧
    (eLpNorm (fun x => ∏ i, u i x) p μ).toReal ≤ ∏ i, (eLpNorm (u i) (q i) μ).toReal := by
  have hb := eLpNorm_finset_prod_le (μ := μ) (p := p) Finset.univ_nonempty hp.symm
    fun i _ => (hu i).aestronglyMeasurable
  have ht := ENNReal.prod_lt_top (s := Finset.univ) fun i _ => hf i
  refine ⟨hb.trans_lt ht,?_⟩
  rw [← ENNReal.toReal_prod]
  exact ENNReal.toReal_mono ht.ne hb

/-- Interpolation of the norms of one array. At the weights `0` and `1` the two norms agree,
and nothing is assumed about the other endpoint. -/
theorem array_interpolation {κ : Type*} [Fintype κ] {U : X → κ → ℝ} (hU : Measurable U)
    {p₀ p₁ : ℝ≥0∞} {θ : ℝ} (h : p⁻¹ = ENNReal.ofReal (1 - θ) / p₀ + ENNReal.ofReal θ / p₁) :
    (θ ∈ Ioo (0 : ℝ) 1 → eLpNorm (fun x => arrayNorm (U x)) p₀ μ < ⊤ →
      eLpNorm (fun x => arrayNorm (U x)) p₁ μ < ⊤ →
      eLpNorm (fun x => arrayNorm (U x)) p μ < ⊤ ∧
      (eLpNorm (fun x => arrayNorm (U x)) p μ).toReal ≤
        (eLpNorm (fun x => arrayNorm (U x)) p₀ μ).toReal ^ (1 - θ) *
          (eLpNorm (fun x => arrayNorm (U x)) p₁ μ).toReal ^ θ) ∧
    (θ = 0 → eLpNorm (fun x => arrayNorm (U x)) p μ = eLpNorm (fun x => arrayNorm (U x)) p₀ μ) ∧
    (θ = 1 → eLpNorm (fun x => arrayNorm (U x)) p μ =
      eLpNorm (fun x => arrayNorm (U x)) p₁ μ) := by
  have hm := (measurable_length hU).aestronglyMeasurable (μ := μ)
  refine ⟨fun hθ h₀ h₁ => ?_,fun hθ => ?_,fun hθ => ?_⟩
  · obtain ⟨hp,_,hb⟩ := length_interpolation (θ := 1 - θ)
      ⟨sub_pos.mpr hθ.2,sub_lt_self 1 hθ.1⟩ (by rwa [sub_sub_cancel]) ⟨hm,h₀⟩ ⟨hm,h₁⟩
    exact ⟨hp.2,by rwa [sub_sub_cancel] at hb⟩
  · have hp : p = p₀ := by simpa [hθ] using h
    rw [hp]
  · have hp : p = p₁ := by simpa [hθ] using h
    rw [hp]

end Arrays

end Curvature.Recovery
