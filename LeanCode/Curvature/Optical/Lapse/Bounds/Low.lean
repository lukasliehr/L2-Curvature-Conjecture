import Curvature.Optical.Lapse.Leaf.Commutator
import Curvature.Optical.Lapse.Leaf.Estimates
import Curvature.ReferenceLapse.Differentiated.Estimates

/-!
# The provisional threshold and the low lapse norms

Definition `st:fd109-1:lapse-threshold` and Lemma `st:fd109-1:lapse-low`. The normal product of the
data satisfies the hypotheses of `ReferenceLapse.slab_bounds` and `ReferenceLapse.slab_rate` with
the size `leafFactor Λ * η`. In the normal coordinates `Tn = n⁻¹∂ₜn`, one-sided at the caps.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Framed (dT len)
open Bel (ChartPoint)
open GlobalChart (sobolevFactor)
open Green.LogLapse (P R)
open Harmonic (X volumeMeasure)
open ReferenceLapse (lapseThreshold lapseThreshold_pos lapseThreshold_le supFactor gradientFactor
  rateFactor one_le_sobolev one_le_supFactor one_le_gradientFactor rateFactor_nonneg
  eLpNorm_scale)
open ReferenceLapse.NormalEquation (lapseRate)

/-- The threshold `η_*(Λ) = ε_Λ / M_Λ`, with `ε_Λ` the threshold of the differentiated lapse
estimates in `ReferenceLapse.differentiated_bounds`. -/
def provisionalThreshold (Λ : ℝ) : ℝ := lapseThreshold Λ / leafFactor Λ

theorem provisionalThreshold_eq (Λ : ℝ) : provisionalThreshold Λ =
    lapseThreshold Λ / (4 + 3 * (4 / √3 * Λ ^ (3/2:ℝ)) ^ (3/2:ℝ)) := rfl

section Constants
variable {Λ η : ℝ} (hΛ : 1 ≤ Λ)
include hΛ

theorem leafFactor_pos : 0 < leafFactor Λ := lt_of_lt_of_le (by norm_num) (leafFactor_ge hΛ)

/-- **Definition** `st:fd109-1:lapse-threshold`: the threshold is in `(0,1]`. -/
theorem provisionalThreshold_mem : provisionalThreshold Λ ∈ Ioc 0 1 :=
  ⟨div_pos (lapseThreshold_pos hΛ) (leafFactor_pos hΛ),
    (div_le_one (leafFactor_pos hΛ)).mpr ((lapseThreshold_le Λ).trans
      ((by norm_num : (1:ℝ) ≤ 4).trans (leafFactor_ge hΛ)))⟩

theorem leafFactor_mul (hη : η ≤ provisionalThreshold Λ) :
    leafFactor Λ * η ≤ lapseThreshold Λ := by
  rw [mul_comm]
  exact (le_div_iff₀ (leafFactor_pos hΛ)).mp hη

end Constants

/-- The constant of the low lapse norms. -/
def lapseFactor (Λ : ℝ) : ℝ :=
  (1 + 2 * supFactor Λ + gradientFactor Λ + (2 + 4 * (sobolevFactor Λ * supFactor Λ)) * rateFactor Λ
    + 2 * (sobolevFactor Λ * rateFactor Λ)) * leafFactor Λ

theorem lapseFactor_pos {Λ : ℝ} (hΛ : 1 ≤ Λ) : 0 < lapseFactor Λ := by
  have hS₀ : 0 ≤ sobolevFactor Λ := zero_le_one.trans (one_le_sobolev hΛ)
  have hF₀ : 0 ≤ supFactor Λ := zero_le_one.trans (one_le_supFactor hΛ)
  have hG₀ : 0 ≤ gradientFactor Λ := zero_le_one.trans (one_le_gradientFactor hΛ)
  have hE₀ := rateFactor_nonneg hΛ
  have hM₀ := leafFactor_pos hΛ
  unfold lapseFactor
  positivity

namespace Data

local notation "S" => 𝓘(ℝ,X)

variable {s Λ η : ℝ} (B : Data s Λ η) {t : ℝ}

/-- The derivative along the unit normal in the normal coordinates. -/
theorem dT_lapse (ht : t ∈ Icc 0 s) (x : X) :
    B.dT B.n (t,x) = lapseRate B.product t x / B.n (t,x) := by
  have hz : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩
  have hd := (B.lapse_smooth.differentiableOn (by simp) (t,x) hz).hasFDerivWithinAt
  have hc : HasDerivWithinAt (fun r : ℝ => (r,x)) ((1:ℝ),(0:X)) (Icc 0 s) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
  have hm : MapsTo (fun r : ℝ => (r,x)) (Icc 0 s) (slab s) := fun _ hr => ⟨hr,mem_univ _⟩
  have h := (hd.comp_hasDerivWithinAt t hc hm).derivWithin (uniqueDiffOn_Icc B.time.1 t ht)
  have hT : B.T (t,x) = (B.n (t,x))⁻¹ • ((1:ℝ),(0:X)) := by
    rw [Prod.smul_mk,smul_eq_mul,mul_one,smul_zero]
    rfl
  rw [dT,hT,map_smul,smul_eq_mul,div_eq_inv_mul]
  exact congrArg ((B.n (t,x))⁻¹ * ·) h.symm

/-- The low lapse norms on one leaf, with a common constant. -/
structure LowBounds (ht : t ∈ Icc 0 s) : Prop where
  gradient : eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => B.n (t,x)) 2
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (lapseFactor Λ * η)
  hessian : eLpNorm (P (B.leaf_riemannian ht) fun x => B.n (t,x)) 2
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (lapseFactor Λ * η)
  mixed : eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => B.dT B.n (t,x)) 2
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (lapseFactor Λ * η)
  rate : eLpNorm (fun x => B.dT B.n (t,x)) 6
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (lapseFactor Λ * η)
  log : ∀ p : ℝ≥0∞, 2 ≤ p →
    eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => Real.log (B.n (t,x))) p
      (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (lapseFactor Λ * η)
  log_sup : ∀ x, (B.leaf_riemannian ht).differentialNorm (fun x => Real.log (B.n (t,x))) x ≤
    lapseFactor Λ * η
  sum : eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => B.n (t,x)) 2
      (volumeMeasure (B.leaf_riemannian ht)) +
    eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => B.n (t,x)) ⊤
      (volumeMeasure (B.leaf_riemannian ht)) +
    eLpNorm (P (B.leaf_riemannian ht) fun x => B.n (t,x)) 2
      (volumeMeasure (B.leaf_riemannian ht)) +
    eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => B.dT B.n (t,x)) 2
      (volumeMeasure (B.leaf_riemannian ht)) +
    eLpNorm (fun x => B.dT B.n (t,x)) 6 (volumeMeasure (B.leaf_riemannian ht)) ≤
      ENNReal.ofReal (lapseFactor Λ * η)

theorem low_bounds (hη : η ≤ provisionalThreshold Λ) (ht : t ∈ Icc 0 s) : B.LowBounds ht := by
  have hΛ := B.one
  have h₀ := B.range.1
  have hM₀ := leafFactor_pos hΛ
  have hε := leafFactor_mul hΛ hη
  have hε₀ : 0 ≤ leafFactor Λ * η := mul_nonneg hM₀.le h₀
  have hb : eLpNorm (R (B.leaf_riemannian ht)) 2 (volumeMeasure (B.leaf_riemannian ht)) +
      ReferenceLapse.tensorH1 (B.leaf_riemannian ht) (B.leafK t) ≤
        ENNReal.ofReal (leafFactor Λ * η) :=
    (add_le_add le_add_self le_rfl).trans (B.leaf_sum ht)
  have L := (ReferenceLapse.slab_bounds hΛ hε₀ hε B.product_vacuum B.product_maximal ht
    cartesian (B.chart_comparable ht) (B.limit t ht) hb).1
  have Q := ReferenceLapse.slab_rate hΛ hε₀ hε B.product_vacuum B.product_maximal B.graph ht
    (B.leaf_comparable ht) (B.limit t ht) hb
  have hS₀ : 0 ≤ sobolevFactor Λ := zero_le_one.trans (one_le_sobolev hΛ)
  have hF₀ : 0 ≤ supFactor Λ := zero_le_one.trans (one_le_supFactor hΛ)
  have hG₀ : 0 ≤ gradientFactor Λ := zero_le_one.trans (one_le_gradientFactor hΛ)
  have hE₀ := rateFactor_nonneg hΛ
  have hT : (fun x : X => B.dT B.n (t,x)) =
      fun x => lapseRate B.product t x / B.n (t,x) := funext (B.dT_lapse ht)
  have hsq : (leafFactor Λ * η) ^ 2 ≤ leafFactor Λ * η :=
    pow_le_of_le_one hε₀ (hε.trans (lapseThreshold_le Λ)) two_ne_zero
  set ε := leafFactor Λ * η with he
  set N := 2 + 4 * (sobolevFactor Λ * supFactor Λ) with hN
  have hN₀ : 0 ≤ N := by positivity
  have hC : lapseFactor Λ * η = ε + 2 * (supFactor Λ * ε) + gradientFactor Λ * ε +
      N * rateFactor Λ * ε + 2 * (sobolevFactor Λ * rateFactor Λ) * ε := by
    rw [lapseFactor,he]
    ring
  have h₁ : 0 ≤ supFactor Λ * ε := mul_nonneg hF₀ hε₀
  have h₂ : 0 ≤ gradientFactor Λ * ε := mul_nonneg hG₀ hε₀
  have h₃ : 0 ≤ N * rateFactor Λ * ε := mul_nonneg (mul_nonneg hN₀ hE₀) hε₀
  have h₄ : 0 ≤ 2 * (sobolevFactor Λ * rateFactor Λ) * ε := by positivity
  have b₁ := L.gradient
  have b₂ : eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => B.n (t,x)) ⊤
      (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (supFactor Λ * ε) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x =>
      (Real.norm_of_nonneg ((B.leaf_riemannian ht).differentialNorm_nonneg _ x)).trans_le (L.sup x))
  have b₃ := L.hessian
  have b₄ : eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => B.dT B.n (t,x)) 2
      (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (N * rateFactor Λ * ε) := by
    rw [hT]
    refine Q.quotient.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hE₀) hN₀
  have b₅ : eLpNorm (fun x => B.dT B.n (t,x)) 6 (volumeMeasure (B.leaf_riemannian ht)) ≤
      ENNReal.ofReal (2 * (sobolevFactor Λ * rateFactor Λ) * ε) := by
    rw [hT]
    refine (eLpNorm_scale zero_le_two (fun x => ?_) Q.six).trans (ENNReal.ofReal_le_ofReal ?_)
    · have hn := (B.lapse (t,x) ⟨ht,mem_univ _⟩).1
      have hn₀ : 0 < B.n (t,x) := lt_of_lt_of_le (by norm_num) hn
      rw [abs_div,abs_of_pos hn₀,div_le_iff₀ hn₀]
      nlinarith only [abs_nonneg (lapseRate B.product t x),hn]
    · rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq hE₀) hS₀) zero_le_two
  have le {a : ℝ} (ha : a ≤ lapseFactor Λ * η) {b : ℝ≥0∞} (hb : b ≤ ENNReal.ofReal a) :
      b ≤ ENNReal.ofReal (lapseFactor Λ * η) := hb.trans (ENNReal.ofReal_le_ofReal ha)
  refine ⟨le ?_ b₁,le ?_ b₃,le ?_ b₄,le ?_ b₅,fun p hp => le ?_ (L.log p hp),
    fun x => (L.log_sup x).trans ?_,?_⟩
  iterate 6 linarith only [hC,h₁,h₂,h₃,h₄,hε₀]
  refine (add_le_add (add_le_add (add_le_add (add_le_add b₁ b₂) b₃) b₄) b₅).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith only [hC,h₁]

end Data

/-- **Lemma** `st:fd109-1:lapse-low`. The constant is chosen before the length of the slab, the size
and the data, and `η = 0` is allowed. The last clause is the pointwise bound of `a = ∇log n`. -/
theorem lapse_low (Λ : ℝ) (hΛ : 1 ≤ Λ) : ∃ C : ℝ, 0 < C ∧ ∀ (s η : ℝ) (B : Data s Λ η),
    η ≤ provisionalThreshold Λ → ∀ (t : ℝ) (ht : t ∈ Icc 0 s),
      let hg := B.leaf_riemannian ht
      let n : X → ℝ := fun x => B.n (t,x)
      let Tn : X → ℝ := fun x => B.dT B.n (t,x)
      let q : X → ℝ := fun x => Real.log (B.n (t,x))
      eLpNorm (hg.differentialNorm n) 2 (volumeMeasure hg) +
        eLpNorm (hg.differentialNorm n) ⊤ (volumeMeasure hg) +
        eLpNorm (P hg n) 2 (volumeMeasure hg) +
        eLpNorm (hg.differentialNorm Tn) 2 (volumeMeasure hg) +
        eLpNorm Tn 6 (volumeMeasure hg) ≤ ENNReal.ofReal (C * η) ∧
      (∀ p : ℝ≥0∞, 2 ≤ p →
        eLpNorm (hg.differentialNorm q) p (volumeMeasure hg) ≤ ENNReal.ofReal (C * η)) ∧
      ∀ x, hg.differentialNorm q x ≤ C * η :=
  ⟨lapseFactor Λ,lapseFactor_pos hΛ,fun _ _ B hη _ ht =>
    ⟨(B.low_bounds hη ht).sum,(B.low_bounds hη ht).log,(B.low_bounds hη ht).log_sup⟩⟩

end Curvature.Optical.Lapse
