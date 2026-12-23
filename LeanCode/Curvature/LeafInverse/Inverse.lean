import Curvature.LeafInverse.Source.Result

/-!
# Uniform gradient estimates on a reference leaf

`st:a25-leaf-inverse:inverse`. With `E = √det g g⁻¹ - I` the coordinate gradient `Z = Du` solves
`div((I+E)Z) = h + div B` and is curl-free. The flat estimate absorbs `E` for `‖E‖_∞ ≤ γ₀` at both
the known exponent and the requested exponent. The constant is defined before the leaf and is the
same for all pairs of exponents. The text has the comparison factor `Λ = 2`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology
noncomputable section

namespace Curvature.LeafInverse
open Elliptic.Flat (source exponents exponents_range above_one margin cost cost_nonneg cost_eq
  scalarCost S T S_bound flat_inverse_margin source_range pair pair_congr)
open Green (Covector WeakDifferential covectorLength)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable matrix weight)
open GlobalChart (metric)
open Sobolev (HasWeakGradient)

local notation "I" => 𝓘(ℝ,X)

/-- The sum of the bounds of the two source operators. -/
def operatorCost (p : ℝ) : ℝ := max (scalarCost p) 0 + cost p

theorem operatorCost_nonneg (p : ℝ) : 0 ≤ operatorCost p :=
  add_nonneg (le_max_right _ _) (cost_nonneg p)

/-- The largest cost over the exponents of the text. -/
def operatorMax : ℝ := exponents.sup' ⟨2,by simp [exponents]⟩ operatorCost

theorem operatorCost_le {p : ℝ} (hp : p ∈ exponents) : operatorCost p ≤ operatorMax :=
  Finset.le_sup' operatorCost hp

/-- The constant of the gradient estimate for the comparison factor `Λ`. -/
def inverseCost (Λ : ℝ) : ℝ := 1 + Λ^2 * (2 * operatorMax * sourceCost Λ)

theorem operatorMax_nonneg : 0 ≤ operatorMax :=
  (operatorCost_nonneg 2).trans (operatorCost_le (by simp [exponents]))

theorem inverseCost_ge_one (Λ : ℝ) : 1 ≤ inverseCost Λ := by
  have h₁ := operatorMax_nonneg
  have h₂ : 0 ≤ sourceCost Λ := mul_nonneg zero_le_three (by positivity)
  have h₃ : 0 ≤ Λ^2 * (2 * operatorMax * sourceCost Λ) := by positivity
  unfold inverseCost
  linarith

section Flat

variable {E : X → X →L[ℝ] X} {p r : ℝ} {h : X → ℝ} {B Z : X → X}

/-- The flat estimate for representatives, with the bound in terms of the sources. -/
theorem flat_estimate (hp : p ∈ exponents) (hr : r ∈ exponents)
    (hE : AEStronglyMeasurable E volume) (he : ∀ᵐ x ∂(volume : Measure X), ‖E x‖ ≤ margin)
    (hh : MemLp h (ENNReal.ofReal (source p)) volume) (hB : MemLp B (ENNReal.ofReal p) volume)
    (hZ : MemLp Z (ENNReal.ofReal r) volume) (hc : Elliptic.Flat.CurlFree Z)
    (hd : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      pair (fun x => Z x + E x (Z x)) φ = -(∫ x, h x * φ x) + pair B φ) :
    MemLp Z (ENNReal.ofReal p) volume ∧ eLpNorm Z (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * operatorMax) *
        (eLpNorm h (ENNReal.ofReal (source p)) volume +
          eLpNorm B (ENNReal.ofReal p) volume) := by
  have hp₀ := exponents_range hp
  have hp₁ := above_one hp₀
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp₁.le⟩
  haveI : Fact (1 ≤ ENNReal.ofReal r) :=
    ⟨ENNReal.one_le_ofReal.mpr (above_one (exponents_range hr)).le⟩
  haveI : Fact (1 ≤ ENNReal.ofReal (source p)) :=
    ⟨ENNReal.one_le_ofReal.mpr (source_range hp₀).1.le⟩
  have hB' := hB.coeFn_toLp
  have hh' := hh.coeFn_toLp
  obtain ⟨hm,hb⟩ := flat_inverse_margin hp hr hE he (hh.toLp h) (hB.toLp B) hZ hc
    (fun φ hφ hk => by
      rw [hd φ hφ hk,pair_congr hB']
      congr 2
      exact integral_congr_ae (hh'.symm.mono fun x hx => by dsimp only; rw [hx]))
  refine ⟨hm,hb.trans ?_⟩
  have h₁ := S_bound hp₀ (hh.toLp h)
  have h₂ := (T (above_one hp₀)).le_opNorm (hB.toLp B)
  rw [← cost_eq (above_one hp₀)] at h₂
  have h₃ := operatorCost_le hp
  have h₄ : max (scalarCost p) 0 ≤ operatorMax :=
    le_trans (le_add_of_nonneg_right (cost_nonneg p)) h₃
  have h₅ : cost p ≤ operatorMax := le_trans (le_add_of_nonneg_left (le_max_right _ _)) h₃
  have h₆ : 2 * (‖S hp₀ (hh.toLp h)‖ + ‖T (above_one hp₀) (hB.toLp B)‖) ≤
      2 * operatorMax * (‖hh.toLp h‖ + ‖hB.toLp B‖) := by
    have h₇ := h₁.trans (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _))
    have h₈ := h₂.trans (mul_le_mul_of_nonneg_right h₅ (norm_nonneg _))
    linarith
  refine (ENNReal.ofReal_le_ofReal h₆).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two operatorMax_nonneg),
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm,ofReal_norm,
    Lp.enorm_toLp hh,Lp.enorm_toLp hB]

end Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {g : BilinearField I M} (z : Diffeomorph I I M X ∞)

/-- The error `√det g g⁻¹ - I` of the flux matrix in the chart. -/
def fluxError (g : BilinearField I M) (y : X) : X →L[ℝ] X :=
  euclideanOperator (√(matrix (metric g z) y).det • (matrix (metric g z) y)⁻¹ - 1)

theorem flux_split (q : Covector M) (y : X) :
    flux z g q y = coords z q y + fluxError z g y (coords z q y) := by
  ext i
  rw [flux,fluxError,euclideanOperator_apply,euclideanOperator_apply,Matrix.sub_mulVec,
    Matrix.one_mulVec]
  change _ = coords z q y i + (_ - coords z q y i)
  rw [add_sub_cancel]
  rfl

variable [IsManifold I ∞ M] (F : Frame g) (hg : IsRiemannian I g) {σ Λ γ p r : ℝ}
    {f u : M → ℝ} {B : M → X} {q : Covector M}

include hg in
theorem fluxError_continuous : Continuous (fluxError z g) := by
  have hG := GlobalChart.riemannian z hg
  exact ReferenceLapse.operator_continuous fun i j => by
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    exact ((MetricWeights.weight_continuous hG).mul
      (MetricWeights.inverse_continuous hG i j)).sub continuous_const

omit [IsManifold I ∞ M] in
theorem fluxError_ae (hγ : γ ≤ margin)
    (hm : eLpNorm (fluxError z g) ⊤ volume ≤ ENNReal.ofReal γ) :
    ∀ᵐ y ∂(volume : Measure X), ‖fluxError z g y‖ ≤ margin := by
  filter_upwards [ae_le_eLpNormEssSup (μ := (volume : Measure X)) (f := fluxError z g)] with y hy
  rw [← eLpNorm_exponent_top] at hy
  have hb := hy.trans (hm.trans (ENNReal.ofReal_le_ofReal hγ))
  rw [← ofReal_norm] at hb
  exact (ENNReal.ofReal_le_ofReal_iff Elliptic.Flat.margin_pos.le).mp hb

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- `st:a25-leaf-inverse:inverse` for a metric with `Λ⁻¹ ≤ g ≤ Λ` in the chart. The function `u`
has the weak gradient `Du` in the chart, where `q = du`. -/
theorem leaf_inverse (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ) (hγ : γ ≤ margin)
    (hm : eLpNorm (fluxError z g) ⊤ volume ≤ ENNReal.ofReal γ) (hσ : σ = 0 ∨ σ = 1)
    (hA : σ = 1 → eLpNorm (F.rotationSize hg) 3 (volumeMeasure hg) ≤ 1)
    (hp : p ∈ exponents) (hr : r ∈ exponents)
    (hf : MemLp f (ENNReal.ofReal (source p)) (volumeMeasure hg))
    (hB : MemLp B (ENNReal.ofReal p) (volumeMeasure hg))
    (hu : HasWeakGradient ⊤ (u ∘ z.symm) (coords z q))
    (hq : MemLp (covectorLength g q) (ENNReal.ofReal r) (volumeMeasure hg))
    (he : LeafEquation F hg σ q f B) :
    MemLp (covectorLength g q) (ENNReal.ofReal p) (volumeMeasure hg) ∧
      eLpNorm (covectorLength g q) (ENNReal.ofReal p) (volumeMeasure hg) ≤
        ENNReal.ofReal (inverseCost Λ) *
          (eLpNorm f (ENNReal.ofReal (source p)) (volumeMeasure hg) +
            eLpNorm B (ENNReal.ofReal p) (volumeMeasure hg)) := by
  have hZ := (weak_integrable hu).aestronglyMeasurable
  have hp₁ := above_one (exponents_range hp)
  have hr₁ := above_one (exponents_range hr)
  obtain ⟨hi,h₁,h₂,h₃,-⟩ := coordinate_source z F hg hΛ hc hσ hA hp hf hB hu
  obtain ⟨hm',hb⟩ := flat_estimate hp hr (fluxError_continuous z hg).aestronglyMeasurable
    (fluxError_ae z hγ hm) h₁ h₂
    (coords_mem z hg hΛ hc (ENNReal.one_le_ofReal.mpr hr₁.le) hZ hq) (weak_curlFree hu)
    (fun φ hφ hk => by
      rw [← show flux z g q = _ from funext (flux_split z q)]
      exact hi.mp he φ hφ hk)
  have hn := (coords_norms z hg hΛ hc q (ENNReal.one_le_ofReal.mpr hp₁.le)).2
  have hk := hn.trans (mul_le_mul_right (hb.trans (mul_le_mul_right h₃ _)) _)
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
      (mul_nonneg zero_le_two operatorMax_nonneg)),mul_assoc (Λ^2)] at hk
  exact ⟨⟨length_measurable z hg hΛ hc hZ,hn.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm'.2)⟩,hk.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)) _)⟩

/-- The gradient estimate for a weak differential on the leaf. -/
theorem leaf_inverse_weak (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ) (hγ : γ ≤ margin)
    (hm : eLpNorm (fluxError z g) ⊤ volume ≤ ENNReal.ofReal γ) (hσ : σ = 0 ∨ σ = 1)
    (hA : σ = 1 → eLpNorm (F.rotationSize hg) 3 (volumeMeasure hg) ≤ 1)
    (hp : p ∈ exponents) (hr : r ∈ exponents)
    (hf : MemLp f (ENNReal.ofReal (source p)) (volumeMeasure hg))
    (hB : MemLp B (ENNReal.ofReal p) (volumeMeasure hg)) (hu : WeakDifferential hg univ u q)
    (hq : MemLp (covectorLength g q) (ENNReal.ofReal r) (volumeMeasure hg))
    (he : LeafEquation F hg σ q f B) :
    MemLp (covectorLength g q) (ENNReal.ofReal p) (volumeMeasure hg) ∧
      eLpNorm (covectorLength g q) (ENNReal.ofReal p) (volumeMeasure hg) ≤
        ENNReal.ofReal (inverseCost Λ) *
          (eLpNorm f (ENNReal.ofReal (source p)) (volumeMeasure hg) +
            eLpNorm B (ENNReal.ofReal p) (volumeMeasure hg)) :=
  leaf_inverse z F hg hΛ hc hγ hm hσ hA hp hr hf hB (coords_weak z hu) hq he

end Curvature.LeafInverse
