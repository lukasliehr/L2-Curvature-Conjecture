import Curvature.ReferenceLapse.Differentiated.Estimates
import Curvature.Strategy.Framed.Estimates.Calculus

/-!
# Lower derivative bounds for the lapse and its time derivative

Lemma `st:fd154-3:lapse-low`. The reference lapse lemma with `Λ = 2` and size `η = Lm` applies to
the normal product of the data in its own coordinates. The metric is close to the Euclidean one,
so these coordinates also give the cubic bound for `d(Tn)`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg)
open GlobalChart (sobolevFactor)
open Green.LogLapse (K dK P R)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open ReferenceLapse
open ReferenceLapse.NormalEquation (lapseRate)
open Sobolev (ScalarEnergy)
open scoped Sobolev.Homogeneous

local notation "S" => 𝓘(ℝ,X)

set_option synthInstance.maxSize 1536

namespace Framed

variable {s : ℝ} (B : Framed s) {t : ℝ}

/-- The metric of a leaf is within the numerical tolerance `δ_*` of the Euclidean one, in the
essential supremum of the operator norm. -/
def Near (t : ℝ) : Prop :=
  eLpNorm (fun x => euclideanOperator (MetricWeights.matrix (B.leafMetric t) x - 1)) ⊤ volume ≤
    ENNReal.ofReal chartTolerance

/-- The defect `1 - n` is a `C¹` path in the energy space over the closed interval. -/
def EnergyPath : Prop := ∃ w : ℝ → ScalarEnergy, ContDiffOn ℝ 1 w (Icc 0 s) ∧
  ∀ t ∈ Icc 0 s, ⇑(ScalarEnergy.value (w t)) =ᵐ[volume] fun x => 1 - B.n (t,x)

/-- The derivative `w = ∂_t n` in the fixed labels, within the closed interval. -/
def rate (t : ℝ) (x : X) : ℝ := derivWithin (fun r => B.n (r,x)) (Icc 0 s) t

/-- The sum assumed in `st:fd154-3:lapse-low` on one leaf. -/
def lowInput (ht : t ∈ Icc 0 s) : ℝ≥0∞ :=
  let hg := B.leaf_riemannian ht
  let μ := volumeMeasure hg
  B.leafNorm t 2 B.R + eLpNorm (R hg) 2 μ + eLpNorm (K hg (B.leafK t)) 2 μ +
    eLpNorm (dK hg (B.leafK t)) 2 μ

/-- The sum estimated in `st:fd154-3:lapse-low` on one leaf. The second form is extended by zero in
the normal slots for its derivative in the ambient connection. -/
def lowSum (ht : t ∈ Icc 0 s) : ℝ≥0∞ :=
  let hg := B.leaf_riemannian ht
  let μ := volumeMeasure hg
  let n : X → ℝ := fun x => B.n (t,x)
  let Tn : X → ℝ := fun x => B.dT B.n (t,x)
  eLpNorm (P hg n) 2 μ + eLpNorm (fun x => ambientLength B.product (t,x)) 2 μ +
    eLpNorm (B.rate t) 6 μ + eLpNorm (hg.differentialNorm (B.rate t)) 2 μ +
    eLpNorm (hg.differentialNorm Tn) 2 μ + eLpNorm (hg.differentialNorm Tn) 3 μ +
    ⨆ (p : ℝ≥0∞) (_ : 2 ≤ p), eLpNorm (hg.differentialNorm n) p μ

theorem tensorH1_le {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {g : BilinearField S M}
    (hg : IsRiemannian S g)
    (k : Tensor.Field X M 0 2) : tensorH1 hg k ≤
      eLpNorm (K hg k) 2 (volumeMeasure hg) + eLpNorm (dK hg k) 2 (volumeMeasure hg) := by
  have hq (a : ℝ≥0∞) : (a ^ 2) ^ (1/2:ℝ) = a := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have h := ENNReal.rpow_add_le_add_rpow (eLpNorm (K hg k) 2 (volumeMeasure hg) ^ 2)
    (eLpNorm (dK hg k) 2 (volumeMeasure hg) ^ 2) (p := 1/2) (by norm_num) (by norm_num)
  rw [hq,hq] at h
  exact h

/-- On a leaf with `n ≤ 1` the differential of the lapse is at most the one of its logarithm. -/
theorem differential_log (ht : t ∈ Icc 0 s) (x : X) (hn : B.n (t,x) ≤ 1) :
    (B.leaf_riemannian ht).differentialNorm (fun x => B.n (t,x)) x ≤
      (B.leaf_riemannian ht).differentialNorm (fun x => Real.log (B.n (t,x))) x := by
  have hz : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩
  rw [B.log_len ht x,B.differential_len B.lapse_smooth ht x]
  have h : len (B.ds B.n) (t,x) = B.n (t,x) * len B.aa (t,x) := by
    rw [len,show (fun i => B.ds B.n i (t,x)) = fun i => B.n (t,x) * B.aa i (t,x) from
      funext fun i => B.ds_lapse hz i,arrayNorm_smul,abs_of_pos (B.n_pos hz)]
    rfl
  rw [h]
  exact mul_le_of_le_one_left (len_nonneg _ _) hn

end Framed

/-- The constant of the lapse sum, before the factor L. -/
def lowCost : ℝ := 5 * diffFactor 2 + rateFactor 2 + 2 * supFactor 2

/-- **Lemma** `st:fd154-3:lapse-low`. For each `L ≥ 1` there are `b > 0` and `C ≥ 1` depending only
on L. For every datum of size `m ≤ b` whose defect `1 - n` is a `C¹` path in the energy space, each
leaf with the stated comparison, closeness, limit and budget `Lm` has `1/2 ≤ n ≤ 1`, the quadratic
bound of `1 - n`, and the size `Cm` of the stated sum. The hypotheses other than the path are used
on this leaf only. -/
theorem lapse_time_low {L : ℝ} (hL : 1 ≤ L) : ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ {s m : ℝ} (D : NormalData s m), m ≤ b → D.EnergyPath → ∀ {t : ℝ} (ht : t ∈ Icc 0 s),
      Comparable (D.leafMetric t) 2 → D.Near t →
      Tendsto (fun x => D.n (t,x)) (cocompact X) (𝓝 1) →
      D.lowInput ht ≤ ENNReal.ofReal (L*m) →
        (∀ x, 1/2 ≤ D.n (t,x) ∧ D.n (t,x) ≤ 1) ∧ (∀ x, |1 - D.n (t,x)| ≤ C*m^2) ∧
          D.lowSum ht ≤ ENNReal.ofReal (C*m) := by
  have h₂ : (1:ℝ) ≤ 2 := one_le_two
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hS₀ : 0 ≤ sobolevFactor 2 := zero_le_one.trans (one_le_sobolev h₂)
  have hG₀ : 0 ≤ gradientFactor 2 := zero_le_one.trans (one_le_gradientFactor h₂)
  have hF₀ : 0 ≤ supFactor 2 := zero_le_one.trans (one_le_supFactor h₂)
  have hE₀ := rateFactor_nonneg h₂
  have hC₀ := cubicFactor_nonneg h₂
  have hl₀ := lowFactor_nonneg h₂
  have hd₀ : 0 ≤ diffFactor 2 := by
    unfold diffFactor
    positivity
  have hc₀ : 0 ≤ lowCost := by
    unfold lowCost
    positivity
  set q : ℝ := 9 * (4 / √3 * 2 ^ (3/2:ℝ)) ^ 3 with hq
  have hq₀ : 0 ≤ q := by positivity
  refine ⟨min 1 (lapseThreshold 2 / L),lt_min one_pos (div_pos (lapseThreshold_pos h₂) hL₀),
    1 + lowCost * L + q * L^2,by nlinarith [mul_nonneg hc₀ hL₀.le,mul_nonneg hq₀ (sq_nonneg L)],
    fun {s m} D hm hp {t} ht hc hn hl hb => ?_⟩
  have hm₀ := D.size.le
  set η := L*m with he
  have hη₀ : 0 ≤ η := mul_nonneg hL₀.le hm₀
  have hη : η ≤ lapseThreshold 2 := by
    rw [he,mul_comm]
    exact (le_div_iff₀ hL₀).mp (hm.trans (min_le_right _ _))
  have hη₁ : η ≤ 1 := hη.trans (lapseThreshold_le 2)
  have hsq : η^2 ≤ η := pow_le_of_le_one hη₀ hη₁ two_ne_zero
  have hb' : eLpNorm (R (D.leaf_riemannian ht)) 2 (volumeMeasure (D.leaf_riemannian ht)) +
      tensorH1 (D.leaf_riemannian ht) (D.leafK t) ≤ ENNReal.ofReal η := by
    refine (add_le_add le_rfl (Framed.tensorH1_le (D.leaf_riemannian ht)
      (D.leafK t))).trans (le_trans ?_ hb)
    rw [← add_assoc]
    exact add_le_add (add_le_add le_add_self le_rfl) le_rfl
  have hv := D.product_vacuum D.vacuum
  have hM := D.product_maximal D.maximal
  have H := (slab_bounds h₂ hη₀ hη hv hM ht cartesian
    ((cartesian_metric (D.leafMetric t)).symm ▸ hc :
      Comparable (GlobalChart.metric (D.leafMetric t) cartesian) 2) hl hb').1
  have Q := slab_rate h₂ hη₀ hη hv hM hp ht hc hl hb'
  obtain ⟨hr,b₁,b₂,-,b₃,b₄,hd⟩ := differentiated_bounds h₂ hη₀ hη hv hM hp ht hc hl hb'
  have hy : Close (D.leafMetric t) cartesian := by
    rw [Close,cartesian_metric]
    exact hn
  have hT : (fun x : X => D.dT D.n (t,x)) = fun x => lapseRate D.product t x / D.n (t,x) :=
    funext (D.dT_lapse ht)
  refine ⟨hr,fun x => ?_,?_⟩
  · have h₀ : 0 ≤ 1 - D.n (t,x) := (hd x).1
    rw [abs_of_nonneg h₀]
    refine (hd x).2.trans ?_
    have h₁ : q * η^2 = q * L^2 * m^2 := by
      rw [he]
      ring
    rw [← hq,h₁]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg m)
    linarith only [mul_nonneg hc₀ hL₀.le]
  have c₁ : eLpNorm (P (D.leaf_riemannian ht) fun x => D.n (t,x)) 2
      (volumeMeasure (D.leaf_riemannian ht)) ≤ ENNReal.ofReal (diffFactor 2 * η) :=
    le_add_self.trans b₂
  have c₂ : eLpNorm (D.rate t) 6 (volumeMeasure (D.leaf_riemannian ht)) ≤
      ENNReal.ofReal (diffFactor 2 * η) := (le_add_self.trans le_self_add).trans b₁
  have c₃ : eLpNorm ((D.leaf_riemannian ht).differentialNorm (D.rate t)) 2
      (volumeMeasure (D.leaf_riemannian ht)) ≤ ENNReal.ofReal (rateFactor 2 * η) :=
    Q.gradient.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq hE₀))
  have c₄ : eLpNorm ((D.leaf_riemannian ht).differentialNorm fun x => D.dT D.n (t,x)) 2
      (volumeMeasure (D.leaf_riemannian ht)) ≤ ENNReal.ofReal (diffFactor 2 * η) := by
    rw [hT]
    exact le_add_self.trans b₁
  have c₅ : eLpNorm ((D.leaf_riemannian ht).differentialNorm fun x => D.dT D.n (t,x)) 3
      (volumeMeasure (D.leaf_riemannian ht)) ≤ ENNReal.ofReal (diffFactor 2 * η) := by
    rw [hT]
    exact b₄ cartesian hy
  have c₆ : ⨆ (p : ℝ≥0∞) (_ : 2 ≤ p), eLpNorm ((D.leaf_riemannian ht).differentialNorm
      fun x => D.n (t,x)) p (volumeMeasure (D.leaf_riemannian ht)) ≤
        ENNReal.ofReal (2 * (supFactor 2 * η)) := iSup₂_le fun p hp => by
    refine (eLpNorm_mono fun x => ?_).trans (H.log p hp)
    rw [Real.norm_of_nonneg ((D.leaf_riemannian ht).differentialNorm_nonneg _ x)]
    exact (D.differential_log ht x (hr x).2).trans (le_abs_self _)
  have n₁ : 0 ≤ diffFactor 2 * η := mul_nonneg hd₀ hη₀
  have n₂ : 0 ≤ rateFactor 2 * η := mul_nonneg hE₀ hη₀
  have n₃ : 0 ≤ 2 * (supFactor 2 * η) := by positivity
  refine (add_le_ofReal (by positivity) n₃ (add_le_ofReal (by positivity) n₁ (add_le_ofReal
    (by positivity) n₁ (add_le_ofReal (by positivity) n₂ (add_le_ofReal (by positivity) n₁
      (add_le_ofReal n₁ n₁ c₁ b₃) c₂) c₃) c₄) c₅) c₆).trans (ENNReal.ofReal_le_ofReal ?_)
  have h₃ : lowCost * L * m = 5 * (diffFactor 2 * η) + rateFactor 2 * η +
      2 * (supFactor 2 * η) := by
    rw [lowCost,he]
    ring
  have h₄ : 0 ≤ q * L^2 * m := by positivity
  linarith only [h₃,h₄,hm₀]

end Curvature.Optical.Lapse
