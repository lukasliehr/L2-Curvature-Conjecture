import Curvature.ProductSlab.Sources.Reference
import Curvature.Strategy.Framed.Estimates.Critical

/-!
# Lapse inputs for the connection estimates

Lemma `st:fd158-1:lapse`. The critical lapse theorem is applied to the normal datum of the reference
data. In the orthonormal frame `|a| = n⁻¹|dn| ≤ 2|dn|` and `|b| = |d(Tn)|`. The norms of `a` between
the exponents two and infinity are at most the larger endpoint norm.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.ProductSlab

/-- An intermediate norm is at most the larger one of two outer norms, for all exponents. -/
theorem norm_intermediate {Y V : Type*} [MeasurableSpace Y] [NormedAddCommGroup V] {μ : Measure Y}
    {f : Y → V} (hf : Measurable fun y => ‖f y‖) {p₀ p p₁ : ℝ≥0∞} (h : p₀ ≠ 0) (h₀ : p₀ ≤ p)
    (h₁ : p ≤ p₁) : eLpNorm f p μ ≤ max (eLpNorm f p₀ μ) (eLpNorm f p₁ μ) := by
  have hr {q : ℝ≥0∞} (hq : p₀ ≤ q) : ENNReal.ofReal (q⁻¹).toReal = q⁻¹ := ENNReal.ofReal_toReal
    (ENNReal.inv_ne_top.mpr ((pos_iff_ne_zero.mpr h).trans_le hq).ne')
  obtain ⟨a,ha⟩ : ∃ a, a = (p₀⁻¹).toReal := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = (p⁻¹).toReal := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = (p₁⁻¹).toReal := ⟨_,rfl⟩
  have a₁ : ENNReal.ofReal a = p₀⁻¹ := ha ▸ hr le_rfl
  have b₁ : ENNReal.ofReal b = p⁻¹ := hb ▸ hr h₀
  have c₁ : ENNReal.ofReal c = p₁⁻¹ := hc ▸ hr (h₀.trans h₁)
  have a₀ : 0 ≤ a := ha ▸ ENNReal.toReal_nonneg
  have c₀ : 0 ≤ c := hc ▸ ENNReal.toReal_nonneg
  have hba : b ≤ a := by
    rw [ha,hb]
    exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr h) (ENNReal.inv_le_inv.mpr h₀)
  have hcb : c ≤ b := by
    rw [hb,hc]
    exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr ((pos_iff_ne_zero.mpr h).trans_le h₀).ne')
      (ENNReal.inv_le_inv.mpr h₁)
  rcases hba.eq_or_lt with hab | hab
  · have he : p₀ = p := inv_injective (a₁.symm.trans (hab ▸ b₁))
    exact he ▸ le_max_left _ _
  have hd : 0 < a - c := by linarith
  have hθ : (a-b)/(a-c) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le,(div_le_one hd).mpr (by linarith)⟩
  have he : ENNReal.ofReal (1-(a-b)/(a-c)) / p₀ + ENNReal.ofReal ((a-b)/(a-c)) / p₁ = p⁻¹ := by
    rw [ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul,← a₁,← b₁,← c₁,← ENNReal.ofReal_mul a₀,
      ← ENNReal.ofReal_mul c₀,← ENNReal.ofReal_add (mul_nonneg a₀ (sub_nonneg.mpr hθ.2))
        (mul_nonneg c₀ hθ.1)]
    congr 1
    field_simp
    ring
  refine (Sequence.interpolation hf hθ he).trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow (le_max_left _ (eLpNorm f p₁ μ)) (sub_nonneg.mpr hθ.2))
    (ENNReal.rpow_le_rpow (le_max_right (eLpNorm f p₀ μ) _) hθ.1)).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hθ.2) hθ.1,sub_add_cancel,ENNReal.rpow_one]

end Curvature.ProductSlab

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Framed (len)
open Harmonic (X volumeMeasure)
open LeafHessian (HessianData Tolerances)

variable {s : ℝ}

/-- The leaf norms of a Borel array between two exponents. -/
theorem Fields.leafSize_between {B : Fields s} {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}
    (hU : BorelArray s U) {t : ℝ} (ht : t ∈ Icc 0 s) {z₀ z z₁ : ℝ≥0∞} (h : z₀ ≠ 0) (h₀ : z₀ ≤ z)
    (h₁ : z ≤ z₁) {c : ℝ≥0∞} (hc₀ : B.leafSize t z₀ U ≤ c) (hc₁ : B.leafSize t z₁ U ≤ c) :
    B.leafSize t z U ≤ c :=
  (ProductSlab.norm_intermediate (hU.slice ht).norm h h₀ h₁).trans (max_le hc₀ hc₁)

/-- **Lemma** `st:fd158-1:lapse`. The thresholds, the constants and the tolerances are chosen for
`K₀` and the dyadic radius `2^j`, before the datum. -/
theorem lapse_inputs {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (j : ℕ) :
    ∃ (dₙ mₙ C Kₗ : ℝ) (N : ℝ → ℝ) (γ β : ℝ), 0 < dₙ ∧ 0 < mₙ ∧ 1 ≤ C ∧ 1 ≤ Kₗ ∧
      Tolerances N γ β ∧
    ∀ {s M ε d : ℝ} (D : ReferenceData K₀ s M ε d), d ≤ dₙ → M*ε ≤ mₙ →
      (∀ {t : ℝ} (ht : t ∈ Icc 0 s), HessianData cartesian (D.leafBasis ht)
        (D.leaf_riemannian ht) (max 2 (2^j)) Kₗ γ β) ∧
      (∀ z ∈ slab s, 1/2 ≤ D.n z ∧ D.n z ≤ 1) ∧
      ∀ t ∈ Icc 0 s, (∀ z : ℝ≥0∞, 2 ≤ z → D.leafSize t z D.a ≤ ENNReal.ofReal (C*(M*ε))) ∧
        D.leafSize t 2 D.b + D.leafSize t 3 D.b ≤ ENNReal.ofReal (C*(M*ε)) := by
  obtain ⟨d₀,m₀,C,Kₗ,N,γ,β,hd₀,hm₀,hC,hKₗ,hT,h⟩ := critical_lapse hK₀ j
  refine ⟨d₀,m₀,2*C,Kₗ,N,γ,β,hd₀,hm₀,by linarith,hKₗ,hT,?_⟩
  intro s M ε d D hd hm
  obtain ⟨h₁,h₂,-,h₃,-⟩ := h D.toNormalData ε M d D.eps D.one_le_M rfl hm ⟨D.nonneg,hd⟩ D.limit
    D.path D.initial D.time_integral
  refine ⟨h₁,h₂,fun t ht => ?_⟩
  have H := D.toFramed.critical_parts (h₃ t ht)
  have hC₀ : 0 ≤ C*(M*ε) := mul_nonneg (zero_le_one.trans hC) D.size_pos.le
  have hv := D.leaf_volume ht
  have hz (x : X) : ((t,x) : ChartPoint) ∈ slab s := ⟨ht,mem_univ x⟩
  have ha (x : X) : |√(∑ i, D.a i (t,x) ^ 2)| ≤ 2 * len (D.ds D.n) (t,x) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine le_of_eq_of_le ?_ (D.aa_le (hz x) (h₂ _ (hz x)).1)
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ =>
      congrArg (· ^ 2) (D.log_lapse (hz x) i))
  have hb {p : ℝ≥0∞} (h₄ : D.sliceNorm (D.gradientLength (D.dT D.n)) p t ≤
      ENNReal.ofReal (C*(M*ε))) : D.leafSize t p D.b ≤ ENNReal.ofReal (C*(M*ε)) := by
    rw [D.sliceNorm_eq ht] at h₄
    rw [Fields.leafSize,hv]
    exact (D.differential_bound ht (D.dT_smooth D.lapse_smooth) hC₀ h₄).bound fun x =>
      (abs_of_nonneg (Real.sqrt_nonneg _)).le
  have a₂ : D.leafSize t 2 D.a ≤ ENNReal.ofReal (2*C*(M*ε)) := by
    have h₄ := H.gradient_two
    rw [D.sliceNorm_eq ht] at h₄
    rw [Fields.leafSize,hv,mul_assoc]
    exact ((D.differential_bound ht D.lapse_smooth hC₀ h₄).scale zero_le_two).bound ha
  have a₃ : D.leafSize t ⊤ D.a ≤ ENNReal.ofReal (2*C*(M*ε)) := by
    have h₄ := (Framed.sliceSup_le_iff ht (D.gradientLength D.n) hC₀).mp H.gradient_sup
    rw [Fields.leafSize,eLpNorm_exponent_top,mul_assoc]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => (ha x).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [← D.differential_len D.lapse_smooth ht x]
    exact h₄ x
  refine ⟨fun z hz => Fields.leafSize_between (.of_continuous fun i => (D.a_smooth i).continuousOn)
    ht (by norm_num) hz le_top a₂ a₃,?_⟩
  rw [show 2*C*(M*ε) = C*(M*ε) + C*(M*ε) by ring]
  exact add_le_ofReal hC₀ hC₀ (hb H.rate_two) (hb H.rate_three)

end Curvature.Optical.Lapse
