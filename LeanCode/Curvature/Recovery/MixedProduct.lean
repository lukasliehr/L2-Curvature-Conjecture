import Curvature.Analysis.FiniteHolder
import Curvature.Recovery.SliceNorms
import Curvature.Recovery.TimeNorms

/-!
# Time and space norms of a product

Lemma `st:fd177-2:mixed-product`. On each slice Hölder's inequality bounds the norm of the product
by the product of the norms, and the time norms follow from `time_product`. The norms are extended,
so no finiteness is assumed. The bulk norm with a weight at most one is bounded by the mixed norm.
The second part states the same bounds for finite arrays on the leaves of a slab.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Recovery

open DivCurl (arrayNorm arrayNorm_nonneg)

private theorem root_ofReal (x : ℝ) : ENNReal.ofReal x ^ (1/2 : ℝ) = ENNReal.ofReal √x := by
  rcases le_or_gt 0 x with h | h
  · rw [Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_rpow_of_nonneg h (by norm_num)
  · rw [ENNReal.ofReal_of_nonpos h.le,ENNReal.zero_rpow_of_pos (by norm_num),
      Real.sqrt_eq_zero_of_nonpos h.le,ENNReal.ofReal_zero]

/-! ### Products on a cut -/

section Cut

open SliceNorms (dt)

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasureSpace X]
  [BorelSpace X] [SFinite (volume : Measure X)] [(volume : Measure X).IsOpenPosMeasure]
  {a b : ℝ} {ρ w : Icc a b × X → ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
  {f : ι → Icc a b × X → ℝ} {P q : ι → ℝ≥0∞} {p : ℝ≥0∞}

omit [SecondCountableTopology X] [SFinite (volume : Measure X)]
  [(volume : Measure X).IsOpenPosMeasure] in
/-- The slice norms at a given time. -/
theorem slice_product (hf : ∀ i, Continuous (f i)) (hp : p⁻¹ = ∑ i, (P i)⁻¹) (t : Icc a b) :
    SliceNorms.norm ρ p (fun z => ∏ i, f i z) t ≤ ∏ i, SliceNorms.norm ρ (P i) (f i) t :=
  eLpNorm_finset_prod_le (f := fun i x => f i (t,x)) Finset.univ_nonempty hp.symm fun i _ =>
    ((hf i).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

omit [(volume : Measure X).IsOpenPosMeasure] in
/-- The bulk norm for a weight between `1/2` and `1`. -/
theorem bulk_le_mixed (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 < ρ z) (hw : Continuous w)
    (hw₁ : ∀ z, w z ∈ Icc (1/2 : ℝ) 1) {F : Icc a b × X → ℝ} (hF : Continuous F) :
    eLpNorm F 2 (SliceNorms.bulk w ρ) ≤ eLpNorm (SliceNorms.norm ρ 2 F) 2 (dt a b) := by
  have h := (SliceNorms.bulk_bounds hρ hρ₀ hw hw₁ hF one_le_two ENNReal.ofNat_ne_top).2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    extended_norm_finite _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow h (by positivity)

/-- **Lemma** `st:fd177-2:mixed-product`, the mixed norms. The time exponents are `2` or `∞` with
at most one `2`. -/
theorem mixed_product (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 < ρ z) (hf : ∀ i, Continuous (f i))
    (hP : ∀ i, 1 ≤ P i) (hp : p⁻¹ = ∑ i, (P i)⁻¹) (hq : ∀ i, q i = 2 ∨ q i = ⊤)
    (hq₁ : ∀ i j, q i = 2 → q j = 2 → i = j) :
    ((∃ i, q i = 2) → eLpNorm (SliceNorms.norm ρ p fun z => ∏ i, f i z) 2 (dt a b) ≤
      ∏ i, eLpNorm (SliceNorms.norm ρ (P i) (f i)) (q i) (dt a b)) ∧
    ((¬∃ i, q i = 2) → eLpNorm (SliceNorms.norm ρ p fun z => ∏ i, f i z) 2 (dt a b) ≤
      ENNReal.ofReal √(b - a) *
        ∏ i, eLpNorm (SliceNorms.norm ρ (P i) (f i)) (q i) (dt a b)) := by
  have h := time_product (ν := dt a b) hq hq₁
    (fun i => SliceNorms.measurable_norm hρ hρ₀ (hf i) (hP i))
    (Eventually.of_forall (slice_product (ρ := ρ) hf hp))
  rwa [interval_mass ordConnected_Icc,Real.volume_Icc,root_ofReal] at h

/-- **Lemma** `st:fd177-2:mixed-product`, the bulk norm with a weight between `1/2` and `1`. -/
theorem bulk_product (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 < ρ z) (hw : Continuous w)
    (hw₁ : ∀ z, w z ∈ Icc (1/2 : ℝ) 1) (hf : ∀ i, Continuous (f i))
    (hP : ∀ i, 1 ≤ P i) (hp : (2 : ℝ≥0∞)⁻¹ = ∑ i, (P i)⁻¹) (hq : ∀ i, q i = 2 ∨ q i = ⊤)
    (hq₁ : ∀ i j, q i = 2 → q j = 2 → i = j) :
    ((∃ i, q i = 2) → eLpNorm (fun z => ∏ i, f i z) 2 (SliceNorms.bulk w ρ) ≤
      ∏ i, eLpNorm (SliceNorms.norm ρ (P i) (f i)) (q i) (dt a b)) ∧
    ((¬∃ i, q i = 2) → eLpNorm (fun z => ∏ i, f i z) 2 (SliceNorms.bulk w ρ) ≤
      ENNReal.ofReal √(b - a) *
        ∏ i, eLpNorm (SliceNorms.norm ρ (P i) (f i)) (q i) (dt a b)) := by
  have hb := bulk_le_mixed hρ hρ₀ hw hw₁ (continuous_finsetProd Finset.univ fun i _ => hf i)
  have h := mixed_product hρ hρ₀ hf hP hp hq hq₁
  exact ⟨fun hi => hb.trans (h.1 hi),fun hi => hb.trans (h.2 hi)⟩

end Cut

/-! ### Products of arrays on the leaves of a slab -/

section Leaves

variable {J : Time.Interval} {Y : J → Type*} [∀ s, MeasurableSpace (Y s)] {M : Type*}
  [MeasurableSpace M] {ℓ : Leaves J Y M} {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → Type*}
  [∀ i, Fintype (κ i)] {U : ∀ i, M → κ i → ℝ} {o : Type*} [Fintype o] {V : M → o → ℝ}
  {P q : ι → ℝ≥0∞} {p : ℝ≥0∞} {c : ℝ}

/-- An array bounded by a product of lengths, at a given time. -/
theorem Leaves.slice_products (hℓ : ℓ.Borel) (hU : ∀ i, Measurable (U i))
    (hp : p⁻¹ = ∑ i, (P i)⁻¹) (hc : 0 ≤ c) (s : J)
    (hV : ∀ x, arrayNorm (V (ℓ.map s x)) ≤ c * ∏ i, arrayNorm (U i (ℓ.map s x))) :
    ℓ.slice p V s ≤ ENNReal.ofReal c * ∏ i, ℓ.slice (P i) (U i) s := by
  have h := extended_products (μ := ℓ.measure s) hp fun i => (hU i).comp (hℓ.map s)
  refine (eLpNorm_mono_real (g := fun x => c * ∏ i, arrayNorm (U i (ℓ.map s x)))
    fun x => ?_).trans ?_
  · rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
    exact hV x
  · rw [← Real.enorm_of_nonneg hc]
    exact (eLpNorm_const_smul c _ p (ℓ.measure s)).le.trans (by gcongr; exact h)

/-- The mixed norms of an array bounded by a product of lengths. -/
theorem Leaves.mixed_products (hℓ : ℓ.Borel) (hU : ∀ i, Measurable (U i))
    (hp : p⁻¹ = ∑ i, (P i)⁻¹) (hq : ∀ i, q i = 2 ∨ q i = ⊤)
    (hq₁ : ∀ i j, q i = 2 → q j = 2 → i = j) (hc : 0 ≤ c)
    (hV : ∀ s x, arrayNorm (V (ℓ.map s x)) ≤ c * ∏ i, arrayNorm (U i (ℓ.map s x))) :
    ((∃ i, q i = 2) → ℓ.mixed 2 p V ≤ ENNReal.ofReal c * ∏ i, ℓ.mixed (q i) (P i) (U i)) ∧
    ((¬∃ i, q i = 2) → ℓ.mixed 2 p V ≤
      ENNReal.ofReal c * (volume J.carrier ^ (1/2 : ℝ) * ∏ i, ℓ.mixed (q i) (P i) (U i))) := by
  have hm (i : ι) : Measurable (ℓ.slice (P i) (U i)) := hℓ.slice (hU i) (P i)
  have h := time_product (ν := SliceMeasurable.timeMeasure J) hq hq₁ hm
    (Eventually.of_forall fun _ => le_rfl)
  rw [time_univ] at h
  have hb : ℓ.mixed 2 p V ≤ ENNReal.ofReal c *
      eLpNorm (fun s => ∏ i, ℓ.slice (P i) (U i) s) 2 (SliceMeasurable.timeMeasure J) := by
    rw [← extended_norm_scale (Finset.measurable_fun_prod _ fun i _ => hm i).aemeasurable]
    refine eLpNorm_mono_enorm fun s => ?_
    simp only [enorm_eq_self]
    exact Leaves.slice_products hℓ hU hp hc s (hV s)
  exact ⟨fun hi => hb.trans (by gcongr; exact h.1 hi),fun hi => hb.trans (by gcongr; exact h.2 hi)⟩

omit [MeasurableSpace M] in
/-- The spacetime norm and the mixed norm `L²L²` for a lapse between two constants. -/
theorem Leaves.bulk_bounds {n₀ n₁ : ℝ} (hn : ∀ s x, ℓ.lapse (ℓ.map s x) ∈ Icc n₀ n₁)
    (V : M → o → ℝ) : ENNReal.ofReal √n₀ * ℓ.mixed 2 2 V ≤ ℓ.bulk V ∧
      ℓ.bulk V ≤ ENNReal.ofReal √n₁ * ℓ.mixed 2 2 V := by
  have hm (n : ℝ) : ENNReal.ofReal √n * ℓ.mixed 2 2 V = (∫⁻ s, ∫⁻ x,
      ‖arrayNorm (V (ℓ.map s x))‖ₑ ^ (2:ℝ) * ENNReal.ofReal n ∂ℓ.measure s
        ∂SliceMeasurable.timeMeasure J) ^ (1/2 : ℝ) := by
    simp only [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),root_ofReal,mul_comm,Leaves.mixed,
      extended_norm_finite _ _ (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    refine congrArg (· ^ (1/2 : ℝ) * _) (lintegral_congr fun s => ?_)
    rw [Leaves.slice,eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat,← ENNReal.rpow_mul]
    norm_num
  rw [hm,hm,Leaves.bulk]
  constructor <;> gcongr with s x
  · exact (hn s x).1
  · exact (hn s x).2

end Leaves

end Curvature.Recovery
