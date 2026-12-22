import Curvature.Geometry.GlobalChart
import Curvature.ReferenceLapse.Low.AmbientLength
import Curvature.ReferenceLapse.Low.Leaf

/-!
# Low lapse bounds in a normal product

Lemma `st:reference-lapse:low:estimates`. On every leaf of a maximal vacuum slab, the ones at
included endpoints too, the equation of the lapse and the bounds of `Low.Leaf` apply. The length of
the ambient derivative of the second form, extended by zero in the normal slots, is bounded by the
leaf lengths of `Low.AmbientLength`. The threshold is `lapseThreshold Λ`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse
open Harmonic (X laplacian volumeMeasure)
open Green.LogLapse (K dK R P continuous_K continuous_dK continuous_R continuous_P)
open GlobalChart (sobolevFactor)
open MetricWeights (Comparable)
open NormalEquation (second smooth_lapse smooth_second lapse_equation)
open Optical.AngularGeometry (NormalSlab)
open Tensor (ofFormField)

local notation "I" => 𝓘(ℝ,X)

/-- The constant of the ambient derivative of the second form. -/
def ambientFactor (Λ : ℝ) : ℝ :=
  2 + 2 * gradientFactor Λ + 2 * sobolevFactor Λ ^ 2 + 4 * supFactor Λ

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {D : NormalSlab J X M} {t Λ η : ℝ}

/-- The identity as a global chart of the space. -/
theorem chart_refl (g : BilinearField I X) :
    GlobalChart.metric g (Diffeomorph.refl I X ∞) = g := by
  funext x
  have h : mfderiv I I (id : X → X) x = ContinuousLinearMap.id ℝ X := mfderiv_id
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  change g x (mfderiv I I (id : X → X) x u) (mfderiv I I (id : X → X) x v) = g x u v
  rw [h]
  rfl

/-- The bounds on one leaf of a maximal vacuum slab. -/
theorem slab_bounds (hΛ : 1 ≤ Λ) (h₀ : 0 ≤ η) (hη : η ≤ lapseThreshold Λ) (hv : D.Vacuum)
    (hm : D.Maximal) (ht : t ∈ J.carrier) (c : Diffeomorph I I M X ∞)
    (hc : Comparable (GlobalChart.metric (D.h t) c) Λ)
    (hl : Tendsto (fun x => D.n (t,x)) (cocompact M) (𝓝 1))
    (hb : eLpNorm (R (D.riemannian t ht)) 2 (volumeMeasure (D.riemannian t ht)) +
      tensorH1 (D.riemannian t ht) (ofFormField (second D t)) ≤ ENNReal.ofReal η) :
    LeafBounds (D.riemannian t ht) (NormalEquation.lapse D t) (ofFormField (second D t)) Λ η ∧
    eLpNorm (fun x => ambientLength D (t,x)) 2 (volumeMeasure (D.riemannian t ht)) ≤
      ENNReal.ofReal (ambientFactor Λ * η) := by
  have hG := D.riemannian t ht
  have hk := smooth_second (D := D) ht
  have hn := smooth_lapse (D := D) ht
  have he (x : M) : laplacian hG (NormalEquation.lapse D t) x =
      K hG (ofFormField (second D t)) x ^ 2 * NormalEquation.lapse D t x := by
    rw [lapse_equation ht x hv hm,mul_comm]
    rfl
  have L := leaf_bounds c hΛ hc h₀ hη hk hn he hl hb
  refine ⟨L,?_⟩
  have h₁ : η ≤ 1 := hη.trans (lapseThreshold_le Λ)
  have hsq : η^2 ≤ η := by nlinarith only [h₀,h₁]
  have hS₀ : 0 ≤ sobolevFactor Λ := zero_le_one.trans (one_le_sobolev hΛ)
  have hG₀ : 0 ≤ gradientFactor Λ := zero_le_one.trans (one_le_gradientFactor hΛ)
  have hF₀ : 0 ≤ supFactor Λ := zero_le_one.trans (one_le_supFactor hΛ)
  have hR : eLpNorm (R hG) 2 (volumeMeasure hG) ≤ ENNReal.ofReal η := le_self_add.trans hb
  have hH : tensorH1 hG (ofFormField (second D t)) ≤ ENNReal.ofReal η := le_add_self.trans hb
  have hK := (tensorH1_bounds hG _).1.trans hH
  have hD := (tensorH1_bounds hG _).2.trans hH
  have cK := continuous_K hG hk
  have cD := continuous_dK hG hk
  have cS : Continuous fun x => K hG (ofFormField (second D t)) x ^ 2 := cK.pow 2
  have cR := continuous_R hG
  have cP := continuous_P hG hn
  have K₀ (x : M) : 0 ≤ K hG (ofFormField (second D t)) x := Real.sqrt_nonneg _
  have D₀ (x : M) : 0 ≤ dK hG (ofFormField (second D t)) x := Real.sqrt_nonneg _
  have R₀ (x : M) : 0 ≤ R hG x := Real.sqrt_nonneg _
  have P₀ (x : M) : 0 ≤ P hG (NormalEquation.lapse D t) x := Real.sqrt_nonneg _
  have b₁ := eLpNorm_sum_le (c := fun x => dK hG (ofFormField (second D t)) x +
      2 * P hG (NormalEquation.lapse D t) x)
    cD.aestronglyMeasurable (cP.const_mul 2).aestronglyMeasurable one_le_two
    (fun x => (abs_of_nonneg (add_nonneg (D₀ x) (mul_nonneg zero_le_two (P₀ x)))).le) hD
    (eLpNorm_scale zero_le_two (fun x => by rw [abs_mul,abs_two]) L.hessian) h₀ (by positivity)
  have c₁ := cD.add (cP.const_mul 2)
  have n₁ (x : M) := add_nonneg (D₀ x) (mul_nonneg zero_le_two (P₀ x))
  have b₂ := eLpNorm_sum_le (c := fun x => (dK hG (ofFormField (second D t)) x +
      2 * P hG (NormalEquation.lapse D t) x) + R hG x)
    c₁.aestronglyMeasurable cR.aestronglyMeasurable one_le_two
    (fun x => (abs_of_nonneg (add_nonneg (n₁ x) (R₀ x))).le) b₁ hR (by positivity) h₀
  have c₂ := c₁.add cR
  have n₂ (x : M) := add_nonneg (n₁ x) (R₀ x)
  have b₃ := eLpNorm_sum_le (c := fun x => (dK hG (ofFormField (second D t)) x +
      2 * P hG (NormalEquation.lapse D t) x) + R hG x + 2 * K hG (ofFormField (second D t)) x ^ 2)
    c₂.aestronglyMeasurable (cS.const_mul 2).aestronglyMeasurable one_le_two
    (fun x => (abs_of_nonneg (add_nonneg (n₂ x) (mul_nonneg zero_le_two (sq_nonneg _)))).le) b₂
    (eLpNorm_scale zero_le_two (fun x => by rw [abs_mul,abs_two]) L.square) (by positivity)
    (by positivity)
  have c₃ := c₂.add (cS.const_mul 2)
  have b₄ := eLpNorm_sum_le (c := fun x => ambientLength D (t,x))
    c₃.aestronglyMeasurable (cK.const_mul (4 * (supFactor Λ * η))).aestronglyMeasurable one_le_two
    (fun x => ?_) b₃ (eLpNorm_scale (A := 4 * (supFactor Λ * η)) (by positivity)
      (fun x => by rw [abs_mul,abs_of_nonneg (show 0 ≤ 4 * (supFactor Λ * η) by positivity)]) hK)
    (by positivity) (by positivity)
  · refine b₄.trans (ENNReal.ofReal_le_ofReal ?_)
    have h₂ := mul_le_mul_of_nonneg_left hsq (sq_nonneg (sobolevFactor Λ))
    have h₃ := mul_le_mul_of_nonneg_left hsq hF₀
    unfold ambientFactor
    linarith only [h₂,h₃]
  · have hA : 0 ≤ ambientLength D (t,x) := Optical.PhaseSlab.size_nonneg D _
    rw [abs_of_nonneg hA]
    refine (ambient_length_le hv hm ht x (L.range x).1).trans (add_le_add_right ?_ _)
    calc
      _ ≤ 4 * K hG (ofFormField (second D t)) x * (supFactor Λ * η) :=
        mul_le_mul_of_nonneg_left (L.sup x) (mul_nonneg (by norm_num) (K₀ x))
      _ = _ := by ring

/-- The constant of the lemma. -/
def lowFactor (Λ : ℝ) : ℝ :=
  9 * sobolevFactor Λ ^ 3 + 1 + 4 * supFactor Λ + gradientFactor Λ + ambientFactor Λ

/-- The bounds on one leaf of the product, with the explicit constant. -/
theorem low_bounds {D : NormalSlab J X X} (hΛ : 1 ≤ Λ) (h₀ : 0 ≤ η) (hη : η ≤ lapseThreshold Λ)
    (hv : D.Vacuum) (hm : D.Maximal) (ht : t ∈ J.carrier) (hc : Comparable (D.h t) Λ)
    (hl : Tendsto (fun x => D.n (t,x)) (cocompact X) (𝓝 1))
    (hb : eLpNorm (R (D.riemannian t ht)) 2 (volumeMeasure (D.riemannian t ht)) +
      tensorH1 (D.riemannian t ht) (ofFormField (second D t)) ≤ ENNReal.ofReal η) :
    let hg := D.riemannian t ht
    let n : X → ℝ := fun x => D.n (t,x)
    let q : X → ℝ := fun x => Real.log (D.n (t,x))
    (∀ x, 0 ≤ 1 - n x ∧ 1 - n x ≤ 9 * (4 / √3 * Λ ^ (3/2:ℝ)) ^ 3 * η ^ 2) ∧
    (∀ x, 1/2 ≤ n x ∧ n x ≤ 1) ∧
    eLpNorm (fun x => n x - 1) ⊤ (volumeMeasure hg) +
      eLpNorm (hg.differentialNorm n) 2 (volumeMeasure hg) +
      eLpNorm (hg.differentialNorm n) ⊤ (volumeMeasure hg) +
      eLpNorm (P hg n) 2 (volumeMeasure hg) ≤ ENNReal.ofReal (lowFactor Λ * η) ∧
    eLpNorm (hg.differentialNorm q) 3 (volumeMeasure hg) +
      eLpNorm (hg.differentialNorm q) 6 (volumeMeasure hg) ≤ ENNReal.ofReal (lowFactor Λ * η) ∧
    eLpNorm (fun x => ambientLength D (t,x)) 2 (volumeMeasure hg) ≤
      ENNReal.ofReal (lowFactor Λ * η) := by
  intro hg n q
  have hc' : Comparable (GlobalChart.metric (D.h t) (Diffeomorph.refl I X ∞)) Λ := by
    rw [chart_refl]
    exact hc
  obtain ⟨L,hA⟩ := slab_bounds hΛ h₀ hη hv hm ht _ hc' hl hb
  have h₁ : η ≤ 1 := hη.trans (lapseThreshold_le Λ)
  have hsq : η^2 ≤ η := by nlinarith only [h₀,h₁]
  have hS₀ : 0 ≤ sobolevFactor Λ := zero_le_one.trans (one_le_sobolev hΛ)
  have hG₀ : 0 ≤ gradientFactor Λ := zero_le_one.trans (one_le_gradientFactor hΛ)
  have hF₀ : 0 ≤ supFactor Λ := zero_le_one.trans (one_le_supFactor hΛ)
  have hA₀ : 0 ≤ ambientFactor Λ := by unfold ambientFactor; positivity
  have h₂ := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ 9 * sobolevFactor Λ ^ 3 by positivity)
  have hSη : 0 ≤ sobolevFactor Λ ^ 3 * η := by positivity
  have hGη := mul_nonneg hG₀ h₀
  have hFη := mul_nonneg hF₀ h₀
  have hAη := mul_nonneg hA₀ h₀
  refine ⟨L.defect,L.range,?_,?_,hA.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have b₁ : eLpNorm (fun x => n x - 1) ⊤ (volumeMeasure hg) ≤
        ENNReal.ofReal (9 * sobolevFactor Λ ^ 3 * η) := by
      rw [eLpNorm_exponent_top]
      refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
      have hd : 0 ≤ 1 - n x := (L.defect x).1
      rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg hd]
      exact (L.defect x).2.trans h₂
    have b₂ : eLpNorm (hg.differentialNorm n) ⊤ (volumeMeasure hg) ≤
        ENNReal.ofReal (supFactor Λ * η) := by
      rw [eLpNorm_exponent_top]
      refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (hg.differentialNorm_nonneg _ x)]
      exact L.sup x
    refine (add_le_add (add_le_add (add_le_add b₁ L.gradient) b₂) L.hessian).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) h₀,← ENNReal.ofReal_add (by positivity) hFη,
      ← ENNReal.ofReal_add (by positivity) hGη]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold lowFactor
    linarith only [hAη,hFη]
  · refine (add_le_add (L.log 3 (by norm_num)) (L.log 6 (by norm_num))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold lowFactor
    linarith only [hAη,hSη,hGη,h₀]
  · unfold lowFactor
    linarith only [hSη,hGη,hFη,h₀]

/-- **Lemma** `st:reference-lapse:low:estimates`. The constant and the threshold are chosen before
the time interval, the slab and the size `η`, and `η = 0` is allowed. The defect and the range are
bounded at every point, and `ambientLength` is the length of `𝐃k` in the observer metric. -/
theorem low_estimates (Λ : ℝ) (hΛ : 1 ≤ Λ) : ∃ C η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
    ∀ (J : Time.Domain) (D : NormalSlab J X X), D.Vacuum → D.Maximal →
      (∀ t ∈ J.carrier, Comparable (D.h t) Λ) →
      (∀ t ∈ J.carrier, Tendsto (fun x => D.n (t,x)) (cocompact X) (𝓝 1)) →
      ∀ η : ℝ, 0 ≤ η → η ≤ η₀ →
      (∀ (t : ℝ) (ht : t ∈ J.carrier), eLpNorm (R (D.riemannian t ht)) 2
        (volumeMeasure (D.riemannian t ht)) + tensorH1 (D.riemannian t ht)
          (ofFormField (second D t)) ≤ ENNReal.ofReal η) →
      ∀ (t : ℝ) (ht : t ∈ J.carrier),
        let hg := D.riemannian t ht
        let n : X → ℝ := fun x => D.n (t,x)
        let q : X → ℝ := fun x => Real.log (D.n (t,x))
        (∀ x, 0 ≤ 1 - n x ∧ 1 - n x ≤ 9 * (4 / √3 * Λ ^ (3/2:ℝ)) ^ 3 * η ^ 2) ∧
        (∀ x, 1/2 ≤ n x ∧ n x ≤ 1) ∧
        eLpNorm (fun x => n x - 1) ⊤ (volumeMeasure hg) +
          eLpNorm (hg.differentialNorm n) 2 (volumeMeasure hg) +
          eLpNorm (hg.differentialNorm n) ⊤ (volumeMeasure hg) +
          eLpNorm (P hg n) 2 (volumeMeasure hg) ≤ ENNReal.ofReal (C * η) ∧
        eLpNorm (hg.differentialNorm q) 3 (volumeMeasure hg) +
          eLpNorm (hg.differentialNorm q) 6 (volumeMeasure hg) ≤ ENNReal.ofReal (C * η) ∧
        eLpNorm (fun x => ambientLength D (t,x)) 2 (volumeMeasure hg) ≤
          ENNReal.ofReal (C * η) :=
  ⟨lowFactor Λ,lapseThreshold Λ,lapseThreshold_pos hΛ,lapseThreshold_le Λ,
    fun _ _ hv hm hc hl _ h₀ hη hb t ht =>
      low_bounds hΛ h₀ hη hv hm ht (hc t ht) (hl t ht) (hb t ht)⟩

end Curvature.ReferenceLapse
