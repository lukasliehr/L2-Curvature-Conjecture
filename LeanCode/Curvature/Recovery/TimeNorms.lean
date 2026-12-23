import Curvature.Measure.ExtendedHolder
import Curvature.Recovery.Lengths
import Curvature.Recovery.Setting.Norms

/-!
# Time norms of products and lapse weights

Lemma `st:xb-176:time-norms`. Extended norms of functions with values in `[0,∞]` satisfy Hölder's
inequality for finite products, without any finiteness assumption since `0 * ∞ = 0`. One exponent
two and exponents `∞` for the other factors give the first bound in (a), and the time measure of the
interval gives the second. For (b) the weight `√n` changes the length of an array on each leaf by a
factor between `2^(-1/2)` and `(3/2)^(1/2)`, and these constants pass through the time norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Recovery

open DivCurl (arrayNorm)

/-! ### Products -/

section Products

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} {ι : Type*}

/-- Hölder's inequality for a finite product of functions with values in `[0,∞]`. The exponents
satisfy `1/r = ∑ 1/q_i`, and the empty product is one with `r = ∞`. -/
theorem extended_finite_product (s : Finset ι) {u : ι → T → ℝ≥0∞} {q : ι → ℝ≥0∞}
    (hu : ∀ i ∈ s, AEMeasurable (u i) ν) {r : ℝ≥0∞} (hr : ∑ i ∈ s, (q i)⁻¹ = r⁻¹) :
    eLpNorm (fun x => ∏ i ∈ s, u i x) r ν ≤ ∏ i ∈ s, eLpNorm (u i) (q i) ν := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    have hr' : r = ⊤ := by simpa using hr.symm
    subst hr'
    simp only [Finset.prod_empty]
    rw [extended_norm_top]
    exact essSup_le_of_ae_le 1 (Eventually.of_forall fun _ => le_rfl)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [Finset.sum_insert ha] at hr
    have hs (i : ι) (hi : i ∈ s) : AEMeasurable (u i) ν := hu i (Finset.mem_insert_of_mem hi)
    have h := ih hs (r := (∑ i ∈ s, (q i)⁻¹)⁻¹) (inv_inv _).symm
    refine (extended_norm_product (p := q a) (q := (∑ i ∈ s, (q i)⁻¹)⁻¹)
      (hu a (Finset.mem_insert_self a s)) (Finset.aemeasurable_fun_prod s hs)
      (by rw [inv_inv]; exact hr)).trans ?_
    gcongr

variable [Fintype ι] {u : T → ℝ≥0∞} {v : ι → T → ℝ≥0∞}

/-- One factor in `L²` and the others bounded. -/
theorem product_two [DecidableEq ι] (hv : ∀ i, Measurable (v i)) (h : ∀ᵐ s ∂ν, u s ≤ ∏ i, v i s)
    (j : ι) : eLpNorm u 2 ν ≤ eLpNorm (v j) 2 ν * ∏ i ∈ Finset.univ.erase j, eLpNorm (v i) ⊤ ν := by
  let q (i : ι) : ℝ≥0∞ := if i = j then 2 else ⊤
  have hq : ∑ i, (q i)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),Finset.sum_eq_zero fun i hi => by
      simp [q,Finset.ne_of_mem_erase hi],add_zero]
    simp [q]
  have hp := extended_finite_product (ν := ν) Finset.univ (fun i _ => (hv i).aemeasurable) hq
  rw [← Finset.mul_prod_erase _ (fun i => eLpNorm (v i) (q i) ν) (Finset.mem_univ j)] at hp
  refine (eLpNorm_mono_enorm_ae (h.mono fun s hs => ?_)).trans (hp.trans (le_of_eq ?_))
  · simpa only [enorm_eq_self] using hs
  · rw [show q j = 2 from if_pos rfl]
    refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
    rw [show q i = ⊤ from if_neg (Finset.ne_of_mem_erase hi)]

/-- All factors bounded. -/
theorem product_top (hv : ∀ i, Measurable (v i)) (h : ∀ᵐ s ∂ν, u s ≤ ∏ i, v i s) :
    eLpNorm u 2 ν ≤ ν univ ^ (1/2 : ℝ) * ∏ i, eLpNorm (v i) ⊤ ν := by
  have hp := extended_finite_product (ν := ν) (q := fun _ => ⊤) (r := ⊤) Finset.univ
    (fun i _ => (hv i).aemeasurable) (by simp)
  have hb : ∀ᵐ s ∂ν, ‖u s‖ₑ ≤ ‖∏ i, eLpNorm (v i) ⊤ ν‖ₑ := by
    rw [extended_norm_top] at hp
    filter_upwards [h,ENNReal.ae_le_essSup (μ := ν) fun s => ∏ i, v i s] with s h₁ h₂
    simpa only [enorm_eq_self] using h₁.trans (h₂.trans hp)
  refine (eLpNorm_mono_enorm_ae hb).trans (le_of_eq ?_)
  rw [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top,enorm_eq_self,mul_comm,ENNReal.toReal_ofNat]

/-- The two bounds of (a) for time exponents `q_i` in `{2,∞}` with at most one of them two. -/
theorem time_product {q : ι → ℝ≥0∞} (hq : ∀ i, q i = 2 ∨ q i = ⊤)
    (hq₁ : ∀ i j, q i = 2 → q j = 2 → i = j) (hv : ∀ i, Measurable (v i))
    (h : ∀ᵐ s ∂ν, u s ≤ ∏ i, v i s) :
    ((∃ i, q i = 2) → eLpNorm u 2 ν ≤ ∏ i, eLpNorm (v i) (q i) ν) ∧
    ((¬∃ i, q i = 2) → eLpNorm u 2 ν ≤ ν univ ^ (1/2 : ℝ) * ∏ i, eLpNorm (v i) (q i) ν) := by
  classical
  constructor
  · rintro ⟨j,hj⟩
    refine (product_two hv h j).trans (le_of_eq ?_)
    rw [← Finset.mul_prod_erase _ (fun i => eLpNorm (v i) (q i) ν) (Finset.mem_univ j),hj]
    refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
    rw [(hq i).resolve_left fun hi' => Finset.ne_of_mem_erase hi (hq₁ i j hi' hj)]
  · intro hn
    refine (product_top hv h).trans (le_of_eq (congrArg _ (Finset.prod_congr rfl fun i _ => ?_)))
    rw [(hq i).resolve_left fun hi => hn ⟨i,hi⟩]

/-- The Lebesgue measure on an interval of times has the mass `|J|`. -/
theorem interval_mass {J : Set ℝ} (hJ : J.OrdConnected) :
    (volume.comap Subtype.val : Measure J) univ = volume J := by
  rw [(MeasurableEmbedding.subtype_coe hJ.measurableSet).comap_apply,image_univ,Subtype.range_coe]

/-- **Lemma** `st:xb-176:time-norms` (a) on an interval `J` of times. -/
theorem interval_products {J : Set ℝ} (hJ : J.OrdConnected) {u : J → ℝ≥0∞} {v : ι → J → ℝ≥0∞}
    (hv : ∀ i, Measurable (v i)) (h : ∀ᵐ s ∂(volume.comap Subtype.val : Measure J),
      u s ≤ ∏ i, v i s) :
    (∀ [DecidableEq ι] (j : ι), eLpNorm u 2 (volume.comap Subtype.val) ≤
      eLpNorm (v j) 2 (volume.comap Subtype.val) *
        ∏ i ∈ Finset.univ.erase j, eLpNorm (v i) ⊤ (volume.comap Subtype.val)) ∧
    eLpNorm u 2 (volume.comap Subtype.val) ≤
      volume J ^ (1/2 : ℝ) * ∏ i, eLpNorm (v i) ⊤ (volume.comap Subtype.val) :=
  ⟨fun j => product_two hv h j,by
    have hp := product_top hv h
    rwa [interval_mass hJ] at hp⟩

end Products

/-! ### Lapse weights -/

section Weights

variable {X F : Type*} [MeasurableSpace X] [Fintype F] {μ : Measure X} {f : X → F → ℝ} {n : X → ℝ}

omit [MeasurableSpace X] in
private theorem weighted_length (c : ℝ) (V : F → ℝ) : arrayNorm (c • V) = |c| * arrayNorm V := by
  rw [DivCurl.arrayNorm_eq,DivCurl.arrayNorm_eq,← Real.norm_eq_abs,← norm_smul]
  rfl

/-- The weight `√n` with `1/2 ≤ n ≤ 3/2` on one leaf. -/
theorem weighted_leaf (hn : ∀ x, n x ∈ Icc (1/2 : ℝ) (3/2)) (p : ℝ≥0∞) :
    ENNReal.ofReal (√2)⁻¹ * eLpNorm (fun x => arrayNorm (f x)) p μ ≤
        eLpNorm (fun x => arrayNorm (√(n x) • f x)) p μ ∧
      eLpNorm (fun x => arrayNorm (√(n x) • f x)) p μ ≤
        ENNReal.ofReal √(3/2) * eLpNorm (fun x => arrayNorm (f x)) p μ := by
  have hs (c : ℝ) (hc : 0 ≤ c) : ENNReal.ofReal c * eLpNorm (fun x => arrayNorm (f x)) p μ =
      eLpNorm (fun x => c * arrayNorm (f x)) p μ := by
    rw [← Real.enorm_of_nonneg hc]
    exact (eLpNorm_const_smul c (fun x => arrayNorm (f x)) p μ).symm
  have h₀ (x : X) := DivCurl.arrayNorm_nonneg (f x)
  have he (x : X) : arrayNorm (√(n x) • f x) = √(n x) * arrayNorm (f x) := by
    rw [weighted_length,abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [he]
  rw [hs _ (by positivity),hs _ (by positivity)]
  constructor <;> refine eLpNorm_mono fun x => ?_ <;>
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (h₀ x)),
      Real.norm_of_nonneg (mul_nonneg (by positivity) (h₀ x))]
  · refine mul_le_mul_of_nonneg_right ?_ (h₀ x)
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by have := (hn x).1; norm_num at this ⊢; exact this)
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hn x).2) (h₀ x)

/-- The weights `√n_s` in the `L²` norm over time and leaves. -/
theorem weighted_time {T : Type*} [MeasurableSpace T] {ν : Measure T} {Y : T → Type*}
    [∀ s, MeasurableSpace (Y s)] {m : ∀ s, Measure (Y s)} {h : ∀ s, Y s → F → ℝ}
    {w : ∀ s, Y s → ℝ} (hw : ∀ s x, w s x ∈ Icc (1/2 : ℝ) (3/2))
    (hU : Measurable fun s => eLpNorm (fun x => arrayNorm (h s x)) 2 (m s)) :
    ENNReal.ofReal (√2)⁻¹ * eLpNorm (fun s => eLpNorm (fun x => arrayNorm (h s x)) 2 (m s)) 2 ν ≤
        eLpNorm (fun s => eLpNorm (fun x => arrayNorm (√(w s x) • h s x)) 2 (m s)) 2 ν ∧
      eLpNorm (fun s => eLpNorm (fun x => arrayNorm (√(w s x) • h s x)) 2 (m s)) 2 ν ≤
        ENNReal.ofReal √(3/2) *
          eLpNorm (fun s => eLpNorm (fun x => arrayNorm (h s x)) 2 (m s)) 2 ν := by
  rw [← extended_norm_scale hU.aemeasurable,← extended_norm_scale hU.aemeasurable]
  constructor <;> refine eLpNorm_mono_enorm fun s => ?_ <;> simp only [enorm_eq_self]
  · exact (weighted_leaf (hw s) 2).1
  · exact (weighted_leaf (hw s) 2).2

end Weights

end Curvature.Recovery
