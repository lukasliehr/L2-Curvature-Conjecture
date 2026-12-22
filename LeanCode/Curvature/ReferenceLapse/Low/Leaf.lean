import Curvature.Calculus.LapseEnergy
import Curvature.ReferenceLapse.Low.Gradient
import Curvature.ReferenceLapse.Low.Potential
import Curvature.Sequence.Holder

/-!
# Low lapse bounds on one leaf

For `st:reference-lapse:low:estimates`. On a leaf with a comparable global chart the lapse equation
`Δn = |k|²n` and the limit `n → 1` give all bounds of the lemma that involve a single leaf. The
defect `1-n` is bounded by the factored source `|k|·|k|`, the gradient by the factored source of its
regularized length with the length of `(dn,k)` and `Y = |Ric| + 2|∇k|`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse
open Harmonic (X laplacian volumeMeasure)
open Green.LogLapse (K V dK R P continuous_K continuous_dK continuous_R continuous_P real_deriv)
open GlobalChart (sobolevFactor)
open MetricWeights (Comparable)

/-- The threshold `η₀(Λ) = min{1, (18S³)^(-1/2)}`. -/
def lapseThreshold (Λ : ℝ) : ℝ := min 1 (√(18 * sobolevFactor Λ ^ 3))⁻¹

/-- The constant `G_* = max{G, (48/√3)S³(G+1)}`. -/
def supFactor (Λ : ℝ) : ℝ :=
  max (gradientFactor Λ) (48 / √3 * sobolevFactor Λ ^ 3 * (gradientFactor Λ + 1))

section Constants

variable {Λ η : ℝ} (hΛ : 1 ≤ Λ)
include hΛ

theorem lapseThreshold_pos : 0 < lapseThreshold Λ := by
  have hS : 0 < sobolevFactor Λ := zero_lt_one.trans_le (one_le_sobolev hΛ)
  exact lt_min one_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))

theorem one_le_supFactor : 1 ≤ supFactor Λ := (one_le_gradientFactor hΛ).trans (le_max_left _ _)

/-- Below the threshold the bound of the defect is at most one half. -/
theorem defect_small (h₀ : 0 ≤ η) (hη : η ≤ lapseThreshold Λ) :
    9 * sobolevFactor Λ ^ 3 * η ^ 2 ≤ 1/2 := by
  have hS : 0 < sobolevFactor Λ := zero_lt_one.trans_le (one_le_sobolev hΛ)
  have hr : 0 < √(18 * sobolevFactor Λ ^ 3) := Real.sqrt_pos.mpr (by positivity)
  have h₁ : η * √(18 * sobolevFactor Λ ^ 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hη.trans (min_le_right _ _)) hr.le).trans_eq
      (inv_mul_cancel₀ hr.ne')
  have h₂ := pow_le_pow_left₀ (mul_nonneg h₀ hr.le) h₁ 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at h₂
  linarith only [h₂]

end Constants

theorem lapseThreshold_le (Λ : ℝ) : lapseThreshold Λ ≤ 1 := min_le_left _ _

section Norms

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a b c : Y → ℝ} {p : ℝ≥0∞} {A B : ℝ}

/-- A function with a bound for its second norm and its values has all norms `2 ≤ p ≤ ∞`. -/
theorem eLpNorm_between (ha : AEStronglyMeasurable a μ) (hp : 2 ≤ p)
    (h₂ : eLpNorm a 2 μ ≤ ENNReal.ofReal A) (h : ∀ᵐ x ∂μ, |a x| ≤ A) :
    eLpNorm a p μ ≤ ENNReal.ofReal A := by
  have h₃ : eLpNorm a ⊤ μ ≤ ENNReal.ofReal A := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound h
  rcases eq_or_ne p ⊤ with rfl | ht
  · exact h₃
  have h₀ : p ≠ 0 := (zero_lt_two.trans_le hp).ne'
  have hq : 2 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal (by norm_num) ht).mpr hp
  have hq₀ : 0 < p.toReal := zero_lt_two.trans_le hq
  let θ := 1 - 2 / p.toReal
  have hθ : θ ∈ Icc (0:ℝ) 1 := by
    refine ⟨sub_nonneg.mpr ((div_le_one hq₀).mpr hq),sub_le_self _ (by positivity)⟩
  have he : ENNReal.ofReal (1-θ) / 2 + ENNReal.ofReal θ / ⊤ = p⁻¹ := by
    rw [ENNReal.div_top,add_zero]
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (ENNReal.inv_ne_top.mpr h₀)).mp ?_
    rw [ENNReal.toReal_div,ENNReal.toReal_ofReal (sub_nonneg.mpr hθ.2),ENNReal.toReal_inv]
    simp only [θ,ENNReal.toReal_ofNat]
    ring
  have hm := Sequence.interpolation (μ := μ) (f := ha.mk a)
    ha.stronglyMeasurable_mk.norm.measurable hθ he
  rw [← eLpNorm_congr_ae ha.ae_eq_mk,← eLpNorm_congr_ae ha.ae_eq_mk,
    ← eLpNorm_congr_ae ha.ae_eq_mk] at hm
  refine hm.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h₂ (sub_nonneg.mpr hθ.2))
    (ENNReal.rpow_le_rpow h₃ hθ.1)).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hθ.2) hθ.1,sub_add_cancel,
    ENNReal.rpow_one]

/-- The triangle inequality for a function bounded by a sum. -/
theorem eLpNorm_sum_le (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hp : 1 ≤ p) (h : ∀ x, |c x| ≤ a x + b x) (hA : eLpNorm a p μ ≤ ENNReal.ofReal A)
    (hB : eLpNorm b p μ ≤ ENNReal.ofReal B) (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B) :
    eLpNorm c p μ ≤ ENNReal.ofReal (A+B) := by
  rw [ENNReal.ofReal_add hA₀ hB₀]
  refine (eLpNorm_mono fun x => ?_).trans ((eLpNorm_add_le ha hb hp).trans (add_le_add hA hB))
  exact (h x).trans (le_abs_self _)

/-- A constant multiple. -/
theorem eLpNorm_scale (hA : 0 ≤ A) (h : ∀ x, |c x| ≤ A * |a x|)
    (hB : eLpNorm a p μ ≤ ENNReal.ofReal B) : eLpNorm c p μ ≤ ENNReal.ofReal (A*B) := by
  rw [ENNReal.ofReal_mul hA]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall h) p).trans (mul_le_mul_right hB _)

end Norms

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {n : M → ℝ} {k : Tensor.Field X M 0 2}

/-- The differential of the logarithm. -/
theorem log_length (hn : ContMDiff I ℝ₀ ∞ n) {x : M} (h : 0 < n x) :
    hg.differentialNorm (fun y => Real.log (n y)) x = (n x)⁻¹ * hg.differentialNorm n x := by
  have hd := differentialNorm_scale hg (a := fun y => Real.log (n y)) (b := n) (x := x)
    (c := (n x)⁻¹) fun v => real_deriv hn x (Real.hasDerivAt_log h.ne') v
  rwa [abs_of_pos (inv_pos.mpr h)] at hd

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The bounds of the lapse on a leaf with `Ric` and `k` of size η. -/
structure LeafBounds (n : M → ℝ) (k : Tensor.Field X M 0 2) (Λ η : ℝ) : Prop where
  defect : ∀ x, 1 - n x ∈ Icc 0 (9 * sobolevFactor Λ ^ 3 * η ^ 2)
  range : ∀ x, n x ∈ Icc (1/2:ℝ) 1
  six : eLpNorm (fun x => 1 - n x) 6 (volumeMeasure hg) ≤ ENNReal.ofReal (sobolevFactor Λ * η)
  gradient : eLpNorm (hg.differentialNorm n) 2 (volumeMeasure hg) ≤ ENNReal.ofReal η
  sup : ∀ x, hg.differentialNorm n x ≤ supFactor Λ * η
  hessian : eLpNorm (P hg n) 2 (volumeMeasure hg) ≤ ENNReal.ofReal (gradientFactor Λ * η)
  log_sup : ∀ x, hg.differentialNorm (fun y => Real.log (n y)) x ≤ 2 * (supFactor Λ * η)
  log : ∀ p : ℝ≥0∞, 2 ≤ p → eLpNorm (hg.differentialNorm fun y => Real.log (n y)) p
    (volumeMeasure hg) ≤ ENNReal.ofReal (2 * (supFactor Λ * η))
  second_six : eLpNorm (K hg k) 6 (volumeMeasure hg) ≤ ENNReal.ofReal (sobolevFactor Λ * η)
  square : eLpNorm (fun x => K hg k x ^ 2) 2 (volumeMeasure hg) ≤
    ENNReal.ofReal (sobolevFactor Λ ^ 2 * η ^ 2)

/-- The sum of the squares in the norm `‖k‖_{H¹}`. -/
theorem tensorH1_sq (k : Tensor.Field X M 0 2) :
    eLpNorm (K hg k) 2 (volumeMeasure hg) ^ 2 + eLpNorm (dK hg k) 2 (volumeMeasure hg) ^ 2 ≤
      tensorH1 hg k ^ 2 := by
  rw [tensorH1,← ENNReal.rpow_natCast (_ ^ _),← ENNReal.rpow_mul]
  norm_num

variable {hg} (c : Diffeomorph I I M X ∞) {Λ η : ℝ}

local notation "ν" => volumeMeasure hg

/-- The low bounds on one leaf. The constants depend on `Λ` only and `η = 0` is allowed. -/
theorem leaf_bounds (hΛ : 1 ≤ Λ) (hc : Comparable (GlobalChart.metric g c) Λ) (h₀ : 0 ≤ η)
    (hη : η ≤ lapseThreshold Λ) (hk : Tensor.RegularOn Initial.basis ∞ k univ)
    (hn : ContMDiff I ℝ₀ ∞ n) (he : ∀ x, laplacian hg n x = K hg k x ^ 2 * n x)
    (hl : Tendsto n (cocompact M) (𝓝 1))
    (hb : eLpNorm (R hg) 2 ν + tensorH1 hg k ≤ ENNReal.ofReal η) :
    LeafBounds hg n k Λ η := by
  letI := GlobalChart.hausdorff c
  set S := sobolevFactor Λ with hSdef
  set G := gradientFactor Λ with hGdef
  have hS₁ : 1 ≤ S := one_le_sobolev hΛ
  have hS₀ : 0 < S := zero_lt_one.trans_le hS₁
  have hG₁ : 1 ≤ G := one_le_gradientFactor hΛ
  have hG₀ : 0 < G := zero_lt_one.trans_le hG₁
  have h₁ : η ≤ 1 := hη.trans (lapseThreshold_le Λ)
  have hsq : η^2 ≤ η := by nlinarith only [h₀,h₁]
  have hR : eLpNorm (R hg) 2 ν ≤ ENNReal.ofReal η := le_self_add.trans hb
  have hH : tensorH1 hg k ≤ ENNReal.ofReal η := le_add_self.trans hb
  have hK := (tensorH1_bounds hg k).1.trans hH
  have hD := (tensorH1_bounds hg k).2.trans hH
  have cK := continuous_K hg hk
  have cD := continuous_dK hg hk
  have cR := continuous_R hg
  have cP := continuous_P hg hn
  have cz := hg.continuous_differentialNorm (hn.of_le (by simp))
  have K₀ (x : M) : 0 ≤ K hg k x := Real.sqrt_nonneg _
  have D₀ (x : M) : 0 ≤ dK hg k x := Real.sqrt_nonneg _
  have R₀ (x : M) : 0 ≤ R hg x := Real.sqrt_nonneg _
  have P₀ (x : M) : 0 ≤ P hg n x := Real.sqrt_nonneg _
  have z₀ (x : M) : 0 ≤ hg.differentialNorm n x := hg.differentialNorm_nonneg n x
  have mem {f : M → ℝ} {p : ℝ≥0∞} {A : ℝ} (cf : Continuous f)
      (hf : eLpNorm f p ν ≤ ENNReal.ofReal A) : MemLp f p ν :=
    ⟨cf.aestronglyMeasurable,hf.trans_lt ENNReal.ofReal_lt_top⟩
  have mK := mem cK hK
  have mD := mem cD hD
  have hS := GlobalChart.sobolevBound c hg hΛ hc
  -- the energy of the defect
  have mV : Integrable (fun x => K hg k x ^ 2) ν := mK.integrable_sq
  have E := Green.classical_lapse_energy hS hn (fun x => sq_nonneg (K hg k x)) mV he hl
  have hV : (eLpNorm (fun x => K hg k x ^ 2) 1 ν).toReal ≤ η^2 := by
    rw [eLpNorm_one_eq_lintegral_enorm,← integral_norm_eq_lintegral_enorm mV.1]
    simp only [Real.norm_eq_abs,abs_sq]
    rw [← N_sq mK]
    exact pow_le_pow_left₀ (N_nonneg _) (N_le h₀ hK) 2
  have hz : eLpNorm (hg.differentialNorm n) 2 ν ≤ ENNReal.ofReal η := by
    rw [eLpNorm_eq E.derivative]
    refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ h₀)
    exact E.energy.trans_le (E.bound.trans hV)
  have mz := mem cz hz
  have hw : ContMDiff I ℝ₀ ∞ (Green.LapseEnergy.w n) := contMDiff_const.sub hn
  have hd : ∀ x, -laplacian hg (Green.LapseEnergy.w n) x ≤ K hg k x * K hg k x := fun x => by
    change -laplacian hg (fun y => 1 - n y) x ≤ _
    rw [Green.LapseEnergy.complement_laplacian hg hn,neg_neg,he x]
    exact (mul_le_of_le_one_right (sq_nonneg _) (E.range x).2).trans_eq (sq _)
  have T := Length.tensor hg hk
  have S₃ : 0 < 16 / √3 := by positivity
  have hw₁ (x : M) : 1 - n x ≤ 9 * S^3 * η^2 := by
    refine (potential_upper c hΛ hc T mK mD mK K₀ hw E.value (E.length.symm ▸ mz)
      (.of_forall hd) x).trans ?_
    have hs := (tensorH1_sq hg k).trans (pow_le_pow_left₀ zero_le hH 2)
    have hq : N ν 2 (K hg k)^2 + N ν 2 (dK hg k)^2 ≤ η^2 := by
      have hh := ENNReal.toReal_mono (by finiteness) hs
      rwa [ENNReal.toReal_add (ENNReal.pow_ne_top mK.2.ne) (ENNReal.pow_ne_top mD.2.ne),
        ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_ofReal h₀] at hh
    have hp : N ν 2 (dK hg k) * N ν 2 (K hg k) ≤ η^2 / 2 := by
      nlinarith only [hq,sq_nonneg (N ν 2 (dK hg k) - N ν 2 (K hg k))]
    have h₃ : 16 / √3 / 2 ≤ 9 := by
      rw [div_div,div_le_iff₀ (by positivity)]
      nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
    calc
      _ = 16 / √3 * S^3 * (N ν 2 (dK hg k) * N ν 2 (K hg k)) := mul_assoc _ _ _
      _ ≤ 16 / √3 * S^3 * (η^2 / 2) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 16 / √3 / 2 * (S^3 * η^2) := by ring
      _ ≤ 9 * (S^3 * η^2) := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ = _ := by ring
  have hsmall := defect_small hΛ h₀ hη
  have hr (x : M) : n x ∈ Icc (1/2:ℝ) 1 :=
    ⟨by linarith only [hw₁ x,hsmall],(E.range x).2⟩
  -- the gradient
  obtain ⟨-,hP,hu⟩ := lapse_gradient hg c hΛ hc ⟨h₀,h₁⟩ hk hn E.range he
    (hR.trans (ENNReal.ofReal_le_one.mpr h₁)) hH hz
  have mP := mem cP hP
  have H := (Length.gradient hg hn).join T
  let q : M → ℝ := fun x => R hg x + 2 * dK hg k x
  have hq : eLpNorm q 2 ν ≤ ENNReal.ofReal (η + 2*η) :=
    eLpNorm_sum_le cR.aestronglyMeasurable (cD.const_mul 2).aestronglyMeasurable one_le_two
      (fun x => (abs_of_nonneg (add_nonneg (R₀ x) (mul_nonneg zero_le_two (D₀ x)))).le) hR
      (eLpNorm_scale zero_le_two (fun x => by rw [abs_mul,abs_two]) hD) h₀ (by positivity)
  have root {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |√(a^2+b^2)| ≤ a+b := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [mul_nonneg ha hb]⟩
  have hH₂ := eLpNorm_sum_le cz.aestronglyMeasurable cK.aestronglyMeasurable one_le_two
    (fun x => root (z₀ x) (K₀ x)) hz hK h₀ h₀
  have hD₂ := eLpNorm_sum_le cP.aestronglyMeasurable cD.aestronglyMeasurable one_le_two
    (fun x => root (P₀ x) (D₀ x)) hP hD (by positivity) h₀
  have mq : MemLp q 2 ν := mem (cR.add (cD.const_mul 2)) hq
  have hg₁ (x : M) : hg.differentialNorm n x ≤ 48 / √3 * S^3 * (G+1) * η := by
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    obtain ⟨su,mu,mdu,lu⟩ := hu τ hτ
    have hb := potential_upper c hΛ hc H (mem H.continuous_left hH₂) (mem H.continuous hD₂) mq
      (fun x => add_nonneg (R₀ x) (mul_nonneg zero_le_two (D₀ x))) su mu mdu
      (.of_forall fun x => (lu x).trans ?_) x
    · have hc : potentialFactor Λ * N ν 2 (fun x => √(P hg n x^2 + dK hg k x^2)) * N ν 2 q ≤
          48 / √3 * S^3 * (G+1) * η := by
        have hD₃ := N_le (by positivity) hD₂
        have hq₃ := N_le (by positivity) hq
        have hF : 0 ≤ potentialFactor Λ := mul_nonneg S₃.le (pow_nonneg hS₀.le 3)
        calc
          _ ≤ potentialFactor Λ * (G*η+η) * (η+2*η) := mul_le_mul
              (mul_le_mul_of_nonneg_left hD₃ hF) hq₃ (N_nonneg _) (by positivity)
          _ = 48 / √3 * S^3 * (G+1) * η^2 := by
              rw [potentialFactor]
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
      have hl : hg.differentialNorm n x ≤ √(hg.differentialNorm n x^2 + τ^2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      linarith only [hb.trans hc,hl]
    · have h₂ : hg.differentialNorm n x ≤ √(hg.differentialNorm n x^2 + K hg k x^2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      have h₃ : K hg k x ≤ √(hg.differentialNorm n x^2 + K hg k x^2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
      calc
        _ = hg.differentialNorm n x * R hg x + K hg k x * (2 * dK hg k x) := by ring
        _ ≤ √(hg.differentialNorm n x^2 + K hg k x^2) * R hg x +
            √(hg.differentialNorm n x^2 + K hg k x^2) * (2 * dK hg k x) := add_le_add
          (mul_le_mul_of_nonneg_right h₂ (R₀ x))
          (mul_le_mul_of_nonneg_right h₃ (mul_nonneg zero_le_two (D₀ x)))
        _ = _ := (mul_add _ _ _).symm
  have hsup (x : M) : hg.differentialNorm n x ≤ supFactor Λ * η :=
    (hg₁ x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h₀)
  have hF₁ := one_le_supFactor hΛ
  have hF₀ : 0 ≤ supFactor Λ * η := by positivity
  -- the logarithm
  have hlog (x : M) : hg.differentialNorm (fun y => Real.log (n y)) x ≤
      2 * hg.differentialNorm n x := by
    have hp : 0 < n x := one_half_pos.trans_le (hr x).1
    rw [log_length hg hn hp]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ one_half_pos (hr x).1).trans_eq (by norm_num))
      (z₀ x)
  have hlog' (x : M) : hg.differentialNorm (fun y => Real.log (n y)) x ≤ 2 * (supFactor Λ * η) :=
    (hlog x).trans (mul_le_mul_of_nonneg_left (hsup x) zero_le_two)
  have hln : ContMDiff I ℝ₀ ∞ fun y => Real.log (n y) := fun x =>
    ContDiffAt.comp_contMDiffAt (f := n)
      (Real.contDiffAt_log.mpr (one_half_pos.trans_le (hr x).1).ne') (hn x)
  have cl := hg.continuous_differentialNorm (hln.of_le (by simp))
  -- the second form
  have h₆ : eLpNorm (K hg k) 6 ν ≤ ENNReal.ofReal (S*η) := by
    refine (T.six c hΛ hc (.inl mK.2)).trans ?_
    rw [ENNReal.ofReal_mul hS₀.le]
    exact mul_le_mul_right hD _
  obtain ⟨m₂,b₂⟩ := N_square mK (mem cK h₆) K₀
  refine ⟨fun x => ⟨sub_nonneg.mpr (E.range x).2,hw₁ x⟩,hr,?_,hz,hsup,hP,hlog',fun p hp => ?_,
    h₆,?_⟩
  · have mw : MemLp (fun x => 1 - n x) 6 ν := E.value
    rw [eLpNorm_eq mw]
    exact ENNReal.ofReal_le_ofReal (E.sobolev.trans
      (mul_le_mul_of_nonneg_left (N_le h₀ hz) hS₀.le))
  · refine eLpNorm_between cl.aestronglyMeasurable hp ?_ (.of_forall fun x => ?_)
    · refine (eLpNorm_scale zero_le_two (fun x => ?_) hz).trans (ENNReal.ofReal_le_ofReal ?_)
      · rw [abs_of_nonneg (hg.differentialNorm_nonneg _ x),abs_of_nonneg (z₀ x)]
        exact hlog x
      · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h₀ hF₁) zero_le_two
    · rw [abs_of_nonneg (hg.differentialNorm_nonneg _ x)]
      exact hlog' x
  · rw [eLpNorm_eq m₂]
    refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq (b₂.trans ?_) (by positivity))
    calc
      _ ≤ η * (S*η)^3 := mul_le_mul (N_le h₀ hK)
          (pow_le_pow_left₀ (N_nonneg _) (N_le (by positivity) h₆) 3)
          (pow_nonneg (N_nonneg _) 3) h₀
      _ = S^3 * η^4 := by ring
      _ ≤ S^4 * η^4 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hS₁ (by norm_num))
          (by positivity)
      _ = _ := by ring

end Curvature.ReferenceLapse
