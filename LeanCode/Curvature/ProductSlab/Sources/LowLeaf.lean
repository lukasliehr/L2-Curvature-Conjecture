import Curvature.ProductSlab.Sources.LapseInputs

/-!
# Low connection and Ricci norms on each leaf

Lemma `st:fd158-1:low-leaf`. The reference data are normal data, so the vacuum budget bounds the
Ricci curvature, the endpoint norms of `A` and the sixth norm of `A₀` by `Lm`. The other exponents
follow by interpolation. The ordered rotation array satisfies `|r| ≤ √2|A|`, and the divergence of a
frame vector is a trace of `r`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (sign sign_mul)
open DivCurl (arrayNorm)
open Framed (len len_nonneg)
open Green.LogLapse (R)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)

variable {s : ℝ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

namespace Fields

variable {B : Fields s} {U : ι₁ → ChartPoint → ℝ} {V : ι₂ → ChartPoint → ℝ} {t : ℝ} {z : ℝ≥0∞}

/-- The length of a joined array. -/
theorem len_elim (y : ChartPoint) : len (Sum.elim U V) y ≤ len U y + len V y := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (len_nonneg U y) (len_nonneg V y),?_⟩
  rw [Fintype.sum_sum_type]
  have h₁ : len U y ^ 2 = ∑ i, U i y ^ 2 := DivCurl.arrayNorm_sq _
  have h₂ : len V y ^ 2 = ∑ i, V i y ^ 2 := DivCurl.arrayNorm_sq _
  have h₃ := mul_nonneg (len_nonneg U y) (len_nonneg V y)
  simp only [Sum.elim_inl,Sum.elim_inr]
  nlinarith

/-- The leaf norm of a joined array is at most the sum of the two norms. -/
theorem leafSize_elim (hU : BorelArray s U) (hV : BorelArray s V) (ht : t ∈ Icc 0 s)
    (hz : 1 ≤ z) : B.leafSize t z (Sum.elim U V) ≤ B.leafSize t z U + B.leafSize t z V := by
  refine (eLpNorm_mono_real (g := fun x => len U (t,x) + len V (t,x)) fun x => ?_).trans
    (eLpNorm_add_le (hU.slice ht).aestronglyMeasurable (hV.slice ht).aestronglyMeasurable hz)
  exact (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (len_elim (t,x))

theorem leafSize_scale (ht : t ∈ Icc 0 s) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y ∈ slab s, len U y ≤ c * len V y) :
    B.leafSize t z U ≤ ENNReal.ofReal c * B.leafSize t z V := by
  refine (eLpNorm_mono_real (g := c • fun x => len V (t,x)) fun x => ?_).trans_eq ?_
  · exact (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (h _ ⟨ht,mem_univ x⟩)
  · rw [eLpNorm_const_smul,Real.enorm_of_nonneg hc]
    rfl

end Fields

/-- The two curvature arrays have the same length. -/
theorem Framed.F_len (B : Framed s) {y : ChartPoint} (hy : y ∈ slab s) :
    len B.F y = len B.R y := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
  change B.F a y ^ 2 = B.R a y ^ 2
  rw [B.F_eq hy a,mul_pow,pow_two (sign _),sign_mul,one_mul]

namespace ReferenceData

variable {K₀ M ε d t : ℝ} (D : ReferenceData K₀ s M ε d)

/-- The provisional norms on one leaf, at the caps too. -/
theorem leaf_parts (ht : t ∈ Icc 0 s) : D.leafSize t 2 D.F ≤ ENNReal.ofReal (M*ε) ∧
    D.leafSize t 2 (D.d D.pairs) ≤ ENNReal.ofReal (M*ε) ∧
    D.leafSize t 2 (D.dt D.pairs) ≤ ENNReal.ofReal (M*ε) ∧
    D.leafSize t 2 (D.d D.pairs₀) ≤ ENNReal.ofReal (M*ε) ∧
    D.leafSize t 2 D.pairs ≤ ENNReal.ofReal (M*ε) ∧
    D.leafSize t 4 D.pairs₀ ≤ ENNReal.ofReal (M*ε) := by
  have h := D.toNormalData.slice_bounds ht
  refine ⟨(Fields.leafSize_mono ht fun y hy => (D.F_len hy).le).trans h.curvature,h.d_spatial,?_,
    h.d_temporal,h.spatial,h.temporal⟩
  exact (D.metricFamily.leafSize_le (fun i => (D.timeArray_smooth D.pairs_smooth i).continuousOn)
    one_le_two ht).trans (D.dt_pairs_le.trans D.parts.2.1)

/-- **Lemma** `st:fd158-1:low-leaf`. The constant is chosen before the datum. The array `D.D` is
`(F,dA,TA,dA₀)`, `D.AA` is `(A,A₀)` and `D.rotationArray` has the ordered entries `(A_i)^j_l`. -/
theorem low_leaf : ∃ C : ℝ, 1 ≤ C ∧ ∀ {K₀ s M ε d : ℝ} (D : ReferenceData K₀ s M ε d), M*ε ≤ 1 →
    (∀ t ∈ Icc 0 s, Comparable (D.leafMetric t) 2) → ∀ {t : ℝ} (ht : t ∈ Icc 0 s),
      (∀ z ∈ Icc (2:ℝ≥0∞) 6, D.leafSize t z D.pairs ≤ ENNReal.ofReal (C*(M*ε))) ∧
      (∀ z ∈ Icc (4:ℝ≥0∞) 6, D.leafSize t z D.AA ≤ ENNReal.ofReal (C*(M*ε))) ∧
      D.leafSize t 2 D.D ≤ ENNReal.ofReal (C*(M*ε)) ∧
      ∑ l, eLpNorm ((D.leaf_riemannian ht).divergence fun x => (D.leafBasis ht).e x l) 3
        (volumeMeasure (D.leaf_riemannian ht)) ≤ ENNReal.ofReal (C*(M*ε)) ∧
      eLpNorm (R (D.leaf_riemannian ht)) 2 (volumeMeasure (D.leaf_riemannian ht)) +
        D.leafSize t 3 D.pairs + D.leafSize t 6 D.pairs + D.leafSize t 3 D.rotationArray +
        D.leafSize t 6 D.rotationArray ≤ ENNReal.ofReal (C*(M*ε)) := by
  obtain ⟨L,hL,h⟩ := vacuum_budget
  refine ⟨8*L,by linarith,?_⟩
  intro K₀ s M ε d D hm hc t ht
  have hm₀ := D.size_pos.le
  have H := Framed.budget_parts (h D.toNormalData hm hc ht)
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆⟩ := D.leaf_parts ht
  let x := L*(M*ε)
  have hx : 0 ≤ x := mul_nonneg (zero_le_one.trans hL) hm₀
  have hmx : M*ε ≤ x := le_mul_of_one_le_left hm₀ hL
  have he : 8*L*(M*ε) = 8*x := mul_assoc _ _ _
  have up {a b : ℝ} (hab : a ≤ b) : ENNReal.ofReal a ≤ ENNReal.ofReal b :=
    ENNReal.ofReal_le_ofReal hab
  have hA : BorelArray s D.pairs := .of_continuous fun i => (D.pairs_smooth i).continuousOn
  have hA₀ : BorelArray s D.pairs₀ := .of_continuous fun i => (D.pairs₀_smooth i).continuousOn
  have a₃ : D.leafSize t 3 D.pairs ≤ ENNReal.ofReal x := H.pairs_three
  have a₆ : D.leafSize t 6 D.pairs ≤ ENNReal.ofReal x := H.pairs_six
  have hA' {z : ℝ≥0∞} (hz : z ∈ Icc (2:ℝ≥0∞) 6) : D.leafSize t z D.pairs ≤ ENNReal.ofReal x :=
    Fields.leafSize_between hA ht (by norm_num) hz.1 hz.2 (p₅.trans (up hmx)) a₆
  have hr {z : ℝ≥0∞} (h₁ : D.leafSize t z D.pairs ≤ ENNReal.ofReal x) :
      D.leafSize t z D.rotationArray ≤ ENNReal.ofReal (√2 * x) := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    exact (Fields.leafSize_scale ht (Real.sqrt_nonneg 2) fun y hy =>
      D.rotationArray_len hy).trans (mul_le_mul_right h₁ _)
  have h2 : √2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h3 : √3 ≤ 7/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hs₂ : 0 ≤ √2 * x := mul_nonneg (Real.sqrt_nonneg 2) hx
  have h2x : √2 * x ≤ 3/2 * x := mul_le_mul_of_nonneg_right h2 hx
  rw [he]
  refine ⟨fun z hz => (hA' hz).trans (up (by linarith)),fun z hz => ?_,?_,?_,?_⟩
  · refine (Fields.leafSize_elim hA hA₀ ht ((by norm_num : (1:ℝ≥0∞) ≤ 4).trans hz.1)).trans ?_
    have h₂ : D.leafSize t z D.pairs₀ ≤ ENNReal.ofReal x := Fields.leafSize_between hA₀ ht
      (by norm_num) hz.1 hz.2 (p₆.trans (up hmx)) H.temporal_six
    exact (add_le_ofReal hx hx (hA' ⟨(by norm_num : (2:ℝ≥0∞) ≤ 4).trans hz.1,hz.2⟩) h₂).trans
      (up (by linarith))
  · have hF : BorelArray s D.F := .of_continuous fun i => (D.F_smooth i).continuousOn
    have hd : BorelArray s (D.d D.pairs) :=
      .of_continuous fun i => (D.d_smooth D.pairs_smooth i).continuousOn
    have ht' : BorelArray s (D.dt D.pairs) :=
      .of_continuous fun i => (D.timeArray_smooth D.pairs_smooth i).continuousOn
    have hd₀ : BorelArray s (D.d D.pairs₀) :=
      .of_continuous fun i => (D.d_smooth D.pairs₀_smooth i).continuousOn
    have q₁ : BorelArray s (Sum.elim (D.dt D.pairs) (D.d D.pairs₀)) := by
      rintro (i | i)
      exacts [ht' i,hd₀ i]
    have q₂ : BorelArray s (Sum.elim (D.d D.pairs) (Sum.elim (D.dt D.pairs) (D.d D.pairs₀))) := by
      rintro (i | i)
      exacts [hd i,q₁ i]
    have r₁ := (Fields.leafSize_elim (B := D.toFields) ht' hd₀ ht one_le_two).trans
      (add_le_ofReal hm₀ hm₀ p₃ p₄)
    have r₂ := (Fields.leafSize_elim (B := D.toFields) hd q₁ ht one_le_two).trans
      (add_le_ofReal hm₀ (add_nonneg hm₀ hm₀) p₂ r₁)
    exact ((Fields.leafSize_elim (B := D.toFields) hF q₂ ht one_le_two).trans
      (add_le_ofReal hm₀ (add_nonneg hm₀ (add_nonneg hm₀ hm₀)) p₁ r₂)).trans
        (up (by linarith))
  · have hl (l : Fin 3) : eLpNorm ((D.leaf_riemannian ht).divergence
        fun x => (D.leafBasis ht).e x l) 3 (volumeMeasure (D.leaf_riemannian ht)) ≤
          ENNReal.ofReal (√3 * (√2 * x)) := by
      have h₁ : eLpNorm ((D.leaf_riemannian ht).divergence fun x => (D.leafBasis ht).e x l) 3
          (volumeMeasure (D.leaf_riemannian ht)) ≤
            ENNReal.ofReal √3 * D.leafSize t 3 D.rotationArray := by
        rw [Fields.leafSize,D.leaf_volume ht]
        refine (eLpNorm_mono_real (g := √3 • fun x => len D.rotationArray (t,x))
          fun x => ?_).trans_eq ?_
        · have h₂ := (D.leafBasis ht).trace_le (D.leaf_riemannian ht) x
          rw [D.leafBasis_rotationSize ht] at h₂
          exact (Real.abs_le_sqrt (Finset.single_le_sum
            (f := fun i => (D.leafBasis ht).trace (D.leaf_riemannian ht) i x ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ l))).trans h₂
        · rw [eLpNorm_const_smul,Real.enorm_of_nonneg (Real.sqrt_nonneg 3)]
          rfl
      refine h₁.trans ?_
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 3)]
      exact mul_le_mul_right (hr a₃) _
    refine (Finset.sum_le_sum fun l _ => hl l).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      ← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_mul zero_le_three]
    refine up ?_
    have h₄ : √3 * (√2 * x) ≤ 7/4 * (3/2 * x) := mul_le_mul h3 h2x hs₂ (by norm_num)
    linarith
  · have hx₂ := add_nonneg hx hx
    refine (add_le_ofReal (add_nonneg (add_nonneg hx₂ hx) hs₂) hs₂ (add_le_ofReal
      (add_nonneg hx₂ hx) hs₂ (add_le_ofReal hx₂ hx (add_le_ofReal hx hx H.ricci a₃) a₆)
        (hr a₃)) (hr a₆)).trans (up (by linarith))

end ReferenceData

end Curvature.Optical.Lapse
