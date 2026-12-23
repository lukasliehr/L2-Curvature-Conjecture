import Curvature.ProductSlab.WaveTransfer.ActualWave
import Curvature.ProductSlab.WaveTransfer.Entries

/-!
# Completed representation of the actual potential

Lemma `st:fd180-2:representation`. Core data with `C_I' ≤ C̄_I`, the band bounds on the original
product and a Sobolev constant `C_S` give one short datum with the same `C_U`, `C_I'` and `α` in
both smallness tests. The independent entries of the frame connection are its connection array. The
constants `K_band = max(1,C_S,C_bands)` and `C_wave` depend only on `K`, `C̄_I`, `C_S` and the band
bound. Every smooth entry U with graph path `(U,TU)` and graph source `□U` has the completed
representation on `[0,S]` with the bounds by `C_wave` and `10⁶K²`, and the radial and paired data
with the same budget.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open FixedPhase (atomConstant)
open Impulse (ShortChart ShortData)
open Restart.Completed (Graph HomOne leafVolume length)
open Strichartz.FixedFace (WaveData)
open Wave.Normal

variable {S : ℝ} {D : Data S} {Λ K ε M η N : ℝ}

/-- The atom constant `K_band = max(1,C_S,C_bands)`. -/
def uniformBand (C_S Cb : ℝ) : ℝ := max 1 (max C_S Cb)

/-- The constant `C_wave`, the maximum of one and the constant of `st:a25-short-atoms:wave` at the
upper bounds `2C̄_IC_U` of `C_i` and `1 + C_S` of `M_n`. -/
def uniformWave (K CI C_S Cb : ℝ) : ℝ :=
  max 1 (shortWaveConstant K (uniformBand C_S Cb) (2 * CI * cauchyConstant K) (1 + C_S))

theorem cauchyConstant_eq (K : ℝ) : cauchyConstant K = 3 * 10 ^ 6 * K ^ 2 := by
  rw [cauchyConstant,chartConstant_eq]
  ring

/-- The norm `N_n = ‖dn‖_{L^∞L³}` is finite, so it is an admissible bound N itself. -/
theorem lapse_norm (h : WaveData D Λ K ε M η) :
    h.chart.cut.whole.slope = ENNReal.ofReal h.chart.cut.whole.slope.toReal :=
  (ENNReal.ofReal_toReal ((lapse_slope h).trans_lt ENNReal.ofReal_lt_top).ne).symm

/-- The smallness of the weight and the threshold bound the coefficients by one. -/
theorem coefficient_le_one (h : WaveData D Λ K ε M η) : K * (M * ε) ≤ 1 :=
  (le_max_right _ _).trans (h.threshold.trans h.chart.weight_le)

/-- The slice bounds and the band bounds with the constant `K_band`. Compact smooth functions are
elements of the gradient completion. -/
theorem entries_estimates (h : WaveData D Λ K ε M η) (H : ShortChart D Λ K ε M η N) {C_S Cb : ℝ}
    (hS : ∀ t ∈ Icc 0 S, ∀ w : HomOne,
      valueSize (D.leaf t) w ≤ ENNReal.ofReal C_S * gradientSize (D.leaf t) w)
    {ψ : FixedPhase.Partition} (hb : H.slab.product.Bands ψ Cb) :
    H.slab.product.Estimates ψ D.entriesAt (uniformBand C_S Cb) where
  bands := hb.mono ((le_max_right _ _).trans (le_max_right _ _))
  array := (entries_mixed h H).trans
    (ENNReal.ofReal_le_ofReal ((coefficient_le_one h).trans (le_max_left _ _)))
  sobolev t ht v hv hc := by
    let φ : Sobolev.Homogeneous.Test ℂ := ⟨v,hv,hc,subset_univ _⟩
    have hl : (fun x => H.slab.product.leaf (t,x)) = D.leaf t := funext fun x => H.slab_leaf (t,x)
    have hm : H.slab.product.μ t = leafVolume (D.leaf t) := congrArg leafVolume hl
    have h₁ : eLpNorm v 6 (leafVolume (D.leaf t)) ≤ ENNReal.ofReal C_S *
        eLpNorm (fun x => length (D.leaf t x) (fderiv ℝ v x)) 2 (leafVolume (D.leaf t)) :=
      (testElement_sizes (𝕜 := ℂ) (G := D.leaf t) φ).1.symm.trans_le
        ((hS t ht (testElement ℂ φ)).trans_eq
          (congrArg _ (testElement_sizes (𝕜 := ℂ) (G := D.leaf t) φ).2))
    have h₂ : H.slab.product.sliceNorm 2 (H.slab.product.grad fun p => v p.2) t =
        eLpNorm (fun x => length (D.leaf t x) (fderiv ℝ v x)) 2 (leafVolume (D.leaf t)) := by
      rw [FixedPhase.Product.sliceNorm,hm,← eLpNorm_norm]
      refine congrArg (fun f : Space → ℝ => eLpNorm f 2 (leafVolume (D.leaf t)))
        (funext fun x => ?_)
      have hp : ((t,x) : Wave.Point 3) ∈ strip 0 S := ⟨ht,mem_univ x⟩
      exact (H.slab.product.norm_grad hp fun p => v p.2).trans
        (congrArg (fun B => length B (fderiv ℝ v x)) (H.slab_leaf (t,x)))
    rw [hm,h₂]
    exact h₁.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      ((le_max_left _ _).trans (le_max_right _ _))) _)

namespace CoreData

variable {h : WaveData D Λ K ε M η} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] [SeparableSpace X] (P : CoreData h X) {CI C_S Cb : ℝ}

/-- The two smallness tests at the actual `C_I'` from the condition at the upper bounds. -/
theorem uniform_tests (hI : 1 ≤ CI) (hP : P.C_I ≤ CI) (hC : 1 ≤ C_S) (h₀ : 0 ≤ N) (h₁ : N ≤ 1)
    (hα : P.α * max 1 (max (cauchyConstant K ^ 2 * CI)
      (2 * √2 * cauchyConstant K * CI * (1 + C_S))) ≤ 1 / 2) :
    cauchyConstant K ^ 2 * P.C_I * P.α ≤ 1 / 2 ∧
      2 * √2 * cauchyConstant K * P.C_I * (1 + C_S * N) * P.α * √S ≤ 1 / 2 := by
  have hU : 0 ≤ cauchyConstant K := zero_le_one.trans (one_le_cauchy h.cut.one_le)
  have hα₀ := P.α_nonneg
  have hI₀ := P.C_I_nonneg
  have hC₀ : 0 ≤ C_S := zero_le_one.trans hC
  constructor
  · calc cauchyConstant K ^ 2 * P.C_I * P.α ≤ cauchyConstant K ^ 2 * CI * P.α := by gcongr
      _ = P.α * (cauchyConstant K ^ 2 * CI) := mul_comm _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        ((le_max_left _ _).trans (le_max_right _ _)) hα₀).trans hα
  · have hs : √S ≤ 1 := Real.sqrt_le_one.mpr D.le_one
    have hn : 1 + C_S * N ≤ 1 + C_S := by nlinarith
    have hn₀ : 0 ≤ 1 + C_S * N := by positivity
    calc 2 * √2 * cauchyConstant K * P.C_I * (1 + C_S * N) * P.α * √S ≤
          2 * √2 * cauchyConstant K * CI * (1 + C_S) * P.α * 1 := by gcongr
      _ = P.α * (2 * √2 * cauchyConstant K * CI * (1 + C_S)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans (le_max_right _ _)) hα₀).trans hα

/-- **Lemma** `st:fd180-2:representation`. Let P be core data with `C_I' ≤ C̄_I`, `C̄_I ≥ 1`, over
fixed-face data at K. On the same product and phases let the band bounds of Definition
`st:fm163-1:bands` hold with a constant `C_bands`, let `C_S ≥ 1` with
`‖w‖_{6,t} ≤ C_S‖dw‖_{2,t}` for every complex w in `Ḣ¹` at each cap, and let
`‖dn‖_{L^∞L³} ≤ N ≤ 1`. If `α max(1,C_U²C̄_I,2√2C_UC̄_I(1+C_S)) ≤ 1/2` for `C_U = 3·10⁶K²`, then the
constants `K_band` and `C_wave`, which depend only on `K`, `C̄_I`, `C_S` and `C_bands`, are at least
one, and there is one short datum with this core, its completed maps, the given partition and the
independent entries of the frame connection. Both of its tests hold with the same `C_U`, `C_I'` and
`α`, its atom constant is `K_band`, and `C_wave` is at least the constant of
`st:a25-short-atoms:wave`. For every smooth real U with `(U,TU)` continuous in the graph and
`F = □U` in the graph source space, the corrected source has a strongly measurable version, and
each version gives the completed representation of U on `[0,S]` with the bounds of the budget and of
Y, and the radial and paired data with this budget. -/
theorem actual_representation (hI : 1 ≤ CI) (hP : P.C_I ≤ CI) (hC : 1 ≤ C_S) (h₀ : 0 ≤ N)
    (h₁ : N ≤ 1) (hS : ∀ t ∈ Icc 0 S, ∀ w : HomOne,
      valueSize (D.leaf t) w ≤ ENNReal.ofReal C_S * gradientSize (D.leaf t) w)
    (hN : h.chart.cut.whole.slope ≤ ENNReal.ofReal N) {ψ : FixedPhase.Partition}
    (hb : (chartOf h h₀ hN).slab.product.Bands ψ Cb)
    (hα : P.α * max 1 (max (cauchyConstant K ^ 2 * CI)
      (2 * √2 * cauchyConstant K * CI * (1 + C_S))) ≤ 1 / 2) :
    cauchyConstant K = 3 * 10 ^ 6 * K ^ 2 ∧ 1 ≤ uniformBand C_S Cb ∧
    1 ≤ uniformWave K CI C_S Cb ∧
    ∃ (hs : cauchyConstant K ^ 2 * P.C_I * P.α ≤ 1 / 2)
      (Q : ShortData (chartOf h h₀ hN) C_S (uniformBand C_S Cb) X),
      Q.impulse = P.impulse (chartOf h h₀ hN) hs ∧ Q.atoms.ψ = ψ ∧ Q.atoms.A = D.entriesAt ∧
      Q.atoms.R = .complex ∧ Q.impulse.C_U = cauchyConstant K ∧ Q.impulse.C_I = P.C_I ∧
      Q.alpha = P.α ∧ Q.impulse.C_U ^ 2 * Q.impulse.C_I * Q.alpha ≤ 1 / 2 ∧
      2 * √2 * Q.impulse.C_U * Q.impulse.C_I * (1 + C_S * N) * Q.alpha * √S ≤ 1 / 2 ∧
      shortWaveConstant K (uniformBand C_S Cb) Q.C_i Q.M_n ≤ uniformWave K CI C_S Cb ∧
      ∀ (φ : D.full.J × Space → ℝ) (y : C(Icc 0 S, Graph (chartWeight η)))
        (F : HomForcing 0 S), Entry D.toFramed φ y F →
        (∃ g, StronglyMeasurable g ∧
          g =ᵐ[stripTime 0 S] Q.corrected D.full (y (zeroCap D),F)) ∧
        ∀ g, StronglyMeasurable g →
          g =ᵐ[stripTime 0 S] Q.corrected D.full (y (zeroCap D),F) →
            ActualWave Q (uniformWave K CI C_S Cb) φ y F g := by
  obtain ⟨t₁,t₂⟩ := P.uniform_tests hI hP hC h₀ h₁ hα
  obtain ⟨Q,q₁,q₂,q₃,q₄,q₅,q₆,q₇,-,-⟩ := P.short_instantiation t₁ (zero_le_one.trans hC) h₀ hS hN
    t₂ (entries_connection (chartOf h h₀ hN)) (entries_estimates h (chartOf h h₀ hN) hS hb)
  have hU : 0 ≤ cauchyConstant K := zero_le_one.trans (one_le_cauchy h.cut.one_le)
  have hw : shortWaveConstant K (uniformBand C_S Cb) Q.C_i Q.M_n ≤ uniformWave K CI C_S Cb := by
    refine (shortWaveConstant_mono h.cut.one_le (by positivity) ?_ ?_).trans (le_max_right _ _)
    · rw [ShortData.C_i,q₅,q₆]
      gcongr
    · rw [ShortData.M_n]
      nlinarith
  refine ⟨cauchyConstant_eq K,le_max_left _ _,le_max_left _ _,t₁,Q,q₁,q₂,q₃,q₄,q₅,q₆,q₇,?_,?_,hw,
    fun φ y F e => actual_wave Q hw e⟩
  · rw [q₅,q₆,q₇]
    exact t₁
  · rw [q₅,q₆,q₇]
    exact t₂

end CoreData
end Curvature.ProductSlab
