import Curvature.Aggregation.OrientedGram.ProductFlux
import Curvature.Aggregation.OrientedGram.SymbolPairing
import Curvature.Optical.Buffer.Angular.PhaseBox

/-!
# The two adjoint identities on the product of two caps

For Lemma `st:p1-adjoint:identity`. The flux formula on `[0,S] × ℝ³` holds for a complex multiple
`zL_ω` of a null direction with `z` smooth and zero off `[0,S] × K₀`. With the pointwise divergence
identities of the two null currents this gives, for every pair of frequencies in `𝒫`,
`∫ e^{iΦ} H dμ₄ = ∫ e^{iΦ} B dμ₄ - [∫ e^{iΦ} R dμ_t]₀^S`. Multiplication by the weight and Fubini
give the two identities for `I[aa'FG]` and `I[c₊F U(G)]`, with every summand integrated separately.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Angular (Space Sphere)
open CapInputs (compact_volumes pairDensity pairSection pairWeight pairing)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Optical.PhaseSlab (slabVolume sliceVolume)
open Slab (side)

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    {K₀ : Set Space}

/-! ### The flux of a complex multiple of a null direction -/

/-- `∫ div (zL) dμ₄ = ∫ z dμ_S - ∫ z dμ_0` for a complex smooth `z` that vanishes off
`[0,S] × K₀`. -/
theorem ray_flux (P : SpherePhase D) {z : Event → ℂ}
    (hz : ContDiffOn ℝ ∞ z (side (Icc 0 S) Space)) (hK : IsCompact K₀)
    (h₀ : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → z q = 0) (θ : Sphere) :
    Integrable (complexDivergence D fun p => Canonical.complexVector (z p) (P.L p θ))
      (slabVolume D) ∧
    (∀ t ∈ Icc 0 S, Integrable (fun x => z (t,x)) (sliceVolume D t)) ∧
    ∫ q, complexDivergence D (fun p => Canonical.complexVector (z p) (P.L p θ)) q ∂slabVolume D =
      (∫ x, z (S,x) ∂sliceVolume D S) - ∫ x, z (0,x) ∂sliceVolume D 0 := by
  have hc : ContDiffOn ℝ ∞ (fun p => P.L p θ) (side (Icc 0 S) Space) :=
    Buffer.vector_contDiff (P.smooth_L (mem_univ θ))
  have hr : SmoothVector (Time.Domain.closedInterval hS) fun p => (z p).re • P.L p θ :=
    Buffer.vector_of_contDiff ((Complex.reCLM.contDiff.comp_contDiffOn hz).smul hc)
  have hi : SmoothVector (Time.Domain.closedInterval hS) fun p => (z p).im • P.L p θ :=
    Buffer.vector_of_contDiff ((Complex.imCLM.contDiff.comp_contDiffOn hz).smul hc)
  obtain ⟨r₁,r₂,r₃⟩ := product_flux hr hK fun q hq hq' => by
    rw [h₀ q hq hq',Complex.zero_re,zero_smul]
  obtain ⟨i₁,i₂,i₃⟩ := product_flux hi hK fun q hq hq' => by
    rw [h₀ q hq hq',Complex.zero_im,zero_smul]
  have hn {t : ℝ} (ht : t ∈ Icc 0 S) (F : Event → ℝ) :
      (fun x => D.n (t,x) * (F (t,x) • P.L (t,x) θ).1) = fun x => F (t,x) := by
    funext x
    have h₁ : D.n (t,x) ≠ 0 := (D.positive t ht x).ne'
    have h₂ : (P.L (t,x) θ).1 = (D.n (t,x))⁻¹ := add_zero _
    rw [Prod.smul_fst,h₂,smul_eq_mul,mul_left_comm,mul_inv_cancel₀ h₁,mul_one]
  have s₁ {t : ℝ} (ht : t ∈ Icc 0 S) : Integrable (fun x => (z (t,x)).re) (sliceVolume D t) := by
    have h := r₂ t ht
    rwa [hn ht fun q => (z q).re] at h
  have s₂ {t : ℝ} (ht : t ∈ Icc 0 S) : Integrable (fun x => (z (t,x)).im) (sliceVolume D t) := by
    have h := i₂ t ht
    rwa [hn ht fun q => (z q).im] at h
  have hc {t : ℝ} (ht : t ∈ Icc 0 S) : Coarea.complexPart
      (∫ x, D.n (t,x) * ((z (t,x)).re • P.L (t,x) θ).1 ∂sliceVolume D t)
      (∫ x, D.n (t,x) * ((z (t,x)).im • P.L (t,x) θ).1 ∂sliceVolume D t) =
        ∫ x, z (t,x) ∂sliceVolume D t := by
    rw [hn ht fun q => (z q).re,hn ht fun q => (z q).im,
      ← Coarea.complexPart_integral (s₁ ht) (s₂ ht)]
    exact integral_congr_ae (.of_forall fun x => Coarea.complexPart_self _)
  refine ⟨Coarea.complexPart_integrable r₁ i₁,fun t ht =>
    (Coarea.complexPart_integrable (s₁ ht) (s₂ ht)).congr
      (.of_forall fun x => Coarea.complexPart_self _),?_⟩
  refine (Coarea.complexPart_integral r₁ i₁).trans ?_
  rw [← hc (right_mem_Icc.mpr hS.le),← hc (left_mem_Icc.mpr hS.le),← Coarea.complexPart_sub]
  exact congrArg₂ _ r₃ i₃

/-! ### Integration in the frequencies -/

section Frequencies

variable {P : SpherePhase D} {Λ δ : ℝ} {ν ν' : Sphere} {η η' : Sphere → ℝ} {v : Space → ℂ}
    (w : CapWeights Λ δ ν ν' η η' v) (hK : IsCompact K₀)

local notation "𝓙" => Time.Domain.closedInterval hS
local notation "𝒫" => capPairs Λ δ ν ν'

/-- On `𝒫` the density is the weight times `e^{iΦ}B`. -/
theorem density_weight (B : Event → Space × Space → ℂ) (q : Event) (z : Space × Space) :
    pairDensity P η η' v B q z = pairWeight η η' v z *
      (oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ * B q z) :=
  mul_left_comm _ _ _

/-- For a fixed pair in `𝒫` the function `e^{iΦ}B` is integrable on the slab and on each slice. -/
theorem PairSymbol.fixed_integrable {B : Event → Space × Space → ℂ} (hB : PairSymbol 𝓙 K₀ 𝒫 B)
    (hK : IsCompact K₀) {z : Space × Space} (hz : z ∈ 𝒫) :
    Integrable (fun q => oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ * B q z)
      (slabVolume D) ∧
    ∀ t ∈ Icc 0 S, Integrable (fun x => oscillation P (t,x) (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
      B (t,x) z) (sliceVolume D t) := by
  have h₁ : ContinuousOn (fun q => oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖)
      (side (Icc 0 S) Space) := Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn (phase_contDiff P _ _ _ _).continuousOn))
  have h₂ : ContinuousOn (fun q => B q z) (side (Icc 0 S) Space) :=
    hB.continuous.comp (Continuous.prodMk_left z).continuousOn fun q hq => ⟨hq,hz⟩
  exact compact_integrable (h₁.mul h₂) hK fun q hq hq' => by rw [hB.off q hq hq' z hz,mul_zero]

include w hK

/-- Fubini: the pairing is the integral in the frequencies of the physical integrals. -/
theorem PairSymbol.frequencies {B : Event → Space × Space → ℂ} (hB : PairSymbol 𝓙 K₀ 𝒫 B) :
    (Integrable (fun z => ∫ q, pairDensity P η η' v B q z ∂slabVolume D) ∧
      pairing P η η' v (slabVolume D) B = ∫ z, ∫ q, pairDensity P η η' v B q z ∂slabVolume D) ∧
    ∀ t ∈ Icc 0 S, Integrable (fun z => ∫ x, pairDensity P η η' v B (t,x) z ∂sliceVolume D t) ∧
      pairing P η η' v ((sliceVolume D t).map (Prod.mk t)) B =
        ∫ z, ∫ x, pairDensity P η η' v B (t,x) z ∂sliceVolume D t := by
  obtain ⟨m₁,m₂⟩ := compact_volumes hS D hK
  obtain ⟨h₁,h₂,-⟩ := hB.integrable (P := P) w hK (slabVolume_mem D) m₁
  refine ⟨⟨h₁.integral_prod_right,h₂.trans (integral_prod_symm _ h₁)⟩,fun t ht => ?_⟩
  have m₃ : (sliceVolume D t).map (Prod.mk t) (Icc 0 S ×ˢ K₀) < ⊤ := by
    rw [Measure.map_apply measurable_prodMk_left (measurableSet_Icc.prod hK.measurableSet)]
    exact (measure_mono fun x hx => hx.2).trans_lt (m₂ t)
  obtain ⟨h₃,h₄,-⟩ := hB.integrable (P := P) w hK (slice_mem D ht) m₃
  have h₅ (z : Space × Space) : ∫ q, pairDensity P η η' v B q z ∂(sliceVolume D t).map (Prod.mk t) =
      ∫ x, pairDensity P η η' v B (t,x) z ∂sliceVolume D t :=
    (MeasurableEmbedding.prodMk_left t MeasurableEmbedding.id).integral_map _
  have h₆ := h₃.integral_prod_right
  have h₇ := h₄.trans (integral_prod_symm _ h₃)
  simp only [h₅] at h₆ h₇
  exact ⟨h₆,h₇⟩

/-- An identity `∫ e^{iΦ}(H - ΣR_i) dμ₄ = -[∫ e^{iΦ}T dμ_t]₀^S` for each pair in `𝒫` gives
`I[H] = -[I_t[T]]₀^S + ΣI[R_i]`. -/
theorem pairing_identity {n : ℕ} {H T : Event → Space × Space → ℂ}
    {R : Fin n → Event → Space × Space → ℂ} (hH : PairSymbol 𝓙 K₀ 𝒫 H)
    (hT : PairSymbol 𝓙 K₀ 𝒫 T) (hR : ∀ i, PairSymbol 𝓙 K₀ 𝒫 (R i))
    (h : ∀ z ∈ 𝒫, ∫ q, oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
        (H q z - ∑ i, R i q z) ∂slabVolume D =
      -((∫ x, oscillation P (S,x) (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ * T (S,x) z ∂sliceVolume D S) -
        ∫ x, oscillation P (0,x) (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ * T (0,x) z
          ∂sliceVolume D 0)) :
    pairing P η η' v (slabVolume D) H =
      -(pairing P η η' v ((sliceVolume D S).map (Prod.mk S)) T -
        pairing P η η' v ((sliceVolume D 0).map (Prod.mk 0)) T) +
          ∑ i, pairing P η η' v (slabVolume D) (R i) := by
  have hS' : S ∈ Icc 0 S := right_mem_Icc.mpr hS.le
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr hS.le
  obtain ⟨⟨-,H₂⟩,-⟩ := hH.frequencies (P := P) w hK
  obtain ⟨-,hT'⟩ := hT.frequencies (P := P) w hK
  obtain ⟨T₁,T₂⟩ := hT' S hS'
  obtain ⟨T₃,T₄⟩ := hT' 0 h0
  have R₁ (i) := ((hR i).frequencies (P := P) w hK).1
  have hz (z : Space × Space) : ∫ q, pairDensity P η η' v H q z ∂slabVolume D =
      -((∫ x, pairDensity P η η' v T (S,x) z ∂sliceVolume D S) -
        ∫ x, pairDensity P η η' v T (0,x) z ∂sliceVolume D 0) +
          ∑ i, ∫ q, pairDensity P η η' v (R i) q z ∂slabVolume D := by
    by_cases hz : z ∈ capPairs Λ δ ν ν'
    · have e₁ := (hH.fixed_integrable (P := P) hK hz).1
      have e₂ (i) := ((hR i).fixed_integrable (P := P) hK hz).1
      have e₃ : ∫ q, oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
          (H q z - ∑ i, R i q z) ∂slabVolume D =
          (∫ q, oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ * H q z ∂slabVolume D) -
            ∑ i, ∫ q, oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ * R i q z
              ∂slabVolume D := by
        rw [← integral_finsetSum _ fun i _ => e₂ i,
          ← integral_sub e₁ (integrable_finsetSum _ fun i _ => e₂ i)]
        exact integral_congr_ae (.of_forall fun q => by
          change _ * (_ - _) = _ - ∑ i, _
          rw [mul_sub,Finset.mul_sum])
      have e₄ := e₃.symm.trans (h z hz)
      simp only [density_weight,integral_const_mul]
      rw [← Finset.mul_sum,← mul_sub,← mul_neg,← mul_add,← e₄,sub_add_cancel]
    · have h₁ (B : Event → Space × Space → ℂ) (q : Event) : pairDensity P η η' v B q z = 0 := by
        rw [density_weight,w.weight.2.2 z hz,zero_mul]
      simp only [h₁,integral_zero,sub_zero,neg_zero,Finset.sum_const_zero,add_zero]
  have I₁ : Integrable fun z => -((∫ x, pairDensity P η η' v T (S,x) z ∂sliceVolume D S) -
      ∫ x, pairDensity P η η' v T (0,x) z ∂sliceVolume D 0) := (T₁.sub T₃).neg
  have I₂ : Integrable fun z => ∑ i, ∫ q, pairDensity P η η' v (R i) q z ∂slabVolume D :=
    integrable_finsetSum _ fun i _ => (R₁ i).1
  rw [H₂,T₂,T₄,Finset.sum_congr rfl fun i _ => (R₁ i).2,integral_congr_ae (.of_forall hz),
    integral_add I₁ I₂,integral_finsetSum _ fun i _ => (R₁ i).1,integral_neg,integral_sub T₁ T₃]

variable {f g : Event → Sphere → ℂ} (hf : P.JointFunction f) (hg : P.JointFunction g)
    (h₀ : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → ∀ θ, f q θ = 0)
    (hq : ∀ q ∈ side (Icc 0 S) Space, ∀ z ∈ capPairs Λ δ ν ν',
      Canonical.q P q (unit z.1) (unit z.2) ≠ 0)
include hf hg h₀ hq

/-- **The first identity.** `I[aa'FG]` is the difference of the traces of `c₊FG` plus the five
integrals of the expanded bulk term. -/
theorem first_identity : pairing P η η' v (slabVolume D) (inputRow P f g) =
    -(pairing P η η' v ((sliceVolume D S).map (Prod.mk S)) (firstTrace P f g) -
      pairing P η η' v ((sliceVolume D 0).map (Prod.mk 0)) (firstTrace P f g)) +
        ∑ i, pairing P η η' v (slabVolume D) fun q z => firstRow P f g q z i := by
  obtain ⟨h₁,h₂,-,h₃,-⟩ := row_symbols hf hg hK.isClosed h₀ (fun _ hz => w.nonzero hz) hq
  refine pairing_identity w hK h₁ h₂ h₃ fun z hz => ?_
  have hz₀ := w.nonzero hz
  have hF := joint_smooth hf (unit z.1)
  have hG := joint_smooth hg (unit z.2)
  have hq' (p : Event) (hp : p.1 ∈ Icc 0 S) : Canonical.q P p (unit z.1) (unit z.2) ≠ 0 :=
    hq p ⟨hp,mem_univ _⟩ z hz
  have hl := norm_ne_zero_iff.mpr hz₀.1
  have hl' := norm_ne_zero_iff.mpr hz₀.2
  have hs := (oscillation_smooth P hF hG hq' hl hl').1.neg
  obtain ⟨-,-,h₄⟩ := ray_flux P hs hK (fun q hq hq' => by
    rw [Canonical.flux₁,h₀ q hq hq',zero_mul,mul_zero,mul_zero,neg_zero]) (unit z.1)
  simp only [integral_neg] at h₄
  refine (integral_congr_ae ((slabVolume_mem D).mono fun q hq => ?_)).symm.trans
    (h₄.trans (by rw [neg_sub_neg,neg_sub]; rfl))
  exact first_pointwise P hF hG hq' hl hl' ⟨hq,mem_univ _⟩

/-- **The second identity.** The third integral of the first identity is the difference of the
traces of `C F U(G)` plus the six integrals of the second expanded bulk term. -/
theorem second_identity : pairing P η η' v (slabVolume D) (fun q z => firstRow P f g q z 2) =
    -(pairing P η η' v ((sliceVolume D S).map (Prod.mk S)) (secondTrace P f g) -
      pairing P η η' v ((sliceVolume D 0).map (Prod.mk 0)) (secondTrace P f g)) +
        ∑ i, pairing P η η' v (slabVolume D) fun q z => secondRow P f g q z i := by
  obtain ⟨-,-,h₁,h₂,h₃⟩ := row_symbols hf hg hK.isClosed h₀ (fun _ hz => w.nonzero hz) hq
  refine pairing_identity w hK (h₂ 2) h₁ h₃ fun z hz => ?_
  have hz₀ := w.nonzero hz
  have hF := joint_smooth hf (unit z.1)
  have hG := joint_smooth hg (unit z.2)
  have hq' (p : Event) (hp : p.1 ∈ Icc 0 S) : Canonical.q P p (unit z.1) (unit z.2) ≠ 0 :=
    hq p ⟨hp,mem_univ _⟩ z hz
  have hl := norm_ne_zero_iff.mpr hz₀.1
  have hl' := norm_ne_zero_iff.mpr hz₀.2
  have hs := (oscillation_smooth P hF hG hq' hl hl').2.neg
  obtain ⟨-,-,h₄⟩ := ray_flux P hs hK (fun q hq hq' => by
    rw [Canonical.flux₂,h₀ q hq hq',zero_mul,mul_zero,mul_zero,neg_zero]) (unit z.2)
  simp only [integral_neg] at h₄
  refine (integral_congr_ae ((slabVolume_mem D).mono fun q hq => ?_)).symm.trans
    (h₄.trans (by rw [neg_sub_neg,neg_sub]; rfl))
  exact second_pointwise P hF hG hq' hl hl' ⟨hq,mem_univ _⟩

end Frequencies

end Curvature.Aggregation.OrientedGram
