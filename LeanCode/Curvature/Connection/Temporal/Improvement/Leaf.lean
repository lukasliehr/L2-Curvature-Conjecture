import Curvature.LeafInverse.Sobolev.Result
import Curvature.ProductSlab.Hessians.Result
import Curvature.ProductSlab.Sources.MixedRules
import Curvature.ProductSlab.Sources.WeakEquation
import Curvature.Recovery.Setting.Linear

/-!
# The normalized solution of the leaf equation

For `st:a20-temporal-connection:improvement`. The scalar inverse is used with `σ = 1` at the
exponent `s = 14/9`, whose source and Sobolev exponents are `r = 42/41` and `p = 42/13`. A solution
with value in `L^p` and gradient in `L^s` has no Sobolev offset, so it is bounded by its inputs. The
difference of two solutions solves the equation with zero inputs, which gives uniqueness.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Temporal.Improvement

open Elliptic.Flat (exponents margin source_values)
open Green (Covector WeakDifferential covectorLength pair)
open GlobalChart (metric)
open Harmonic (X laplacian volumeMeasure)
open LeafInverse (Frame LeafEquation fluxError gainCost gainCost_nonneg gain_values inverseCost
  leaf_inverse_weak leaf_sobolev)
open MetricWeights (Comparable)
open Optical.Lapse (pE sE rE one_le_pE pE_ne)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

theorem ofReal_sE : ENNReal.ofReal (14/9) = sE := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]

theorem ofReal_pE : ENNReal.ofReal (42/13) = pE := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]

theorem ofReal_rE : ENNReal.ofReal (42/41) = rE := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {g : BilinearField I M}

/-- The hypotheses of the gradient theorem `st:a25-leaf-inverse:inverse` on the leaf and its frame
for `σ = 1`. -/
structure InverseHypotheses (z : Diffeomorph I I M X ∞) (F : Frame g) (hg : IsRiemannian I g)
    (γ : ℝ) : Prop where
  comparable : Comparable (metric g z) 2
  margin_le : γ ≤ margin
  flux : eLpNorm (fluxError z g) ⊤ volume ≤ ENNReal.ofReal γ
  rotation : eLpNorm (F.rotationSize hg) 3 (volumeMeasure hg) ≤ 1

/-- The function `u` with the weak differential `q` is a normalized solution of
`Δ_g u = f + ∑ e_l B_l`: its value is in `L^p`, its gradient in `L^s` and it satisfies the leaf
equation of `st:a25-leaf-inverse:inverse` with `σ = 1`. -/
structure NormalizedSolution (F : Frame g) (hg : IsRiemannian I g) (f : M → ℝ) (B : M → X)
    (u : M → ℝ) (q : Covector M) : Prop where
  weak : WeakDifferential hg univ u q
  value : MemLp u pE (volumeMeasure hg)
  gradient : MemLp (covectorLength g q) sE (volumeMeasure hg)
  equation : LeafEquation F hg 1 q f B

/-- The factor of the Sobolev inequality at the exponent `14/9`. -/
def valueCost : ℝ := 2^4 * gainCost (14/9)

theorem valueCost_nonneg : 0 ≤ valueCost := mul_nonneg (by norm_num) (gainCost_nonneg _)

variable {z : Diffeomorph I I M X ∞} {F : Frame g} {hg : IsRiemannian I g} {γ : ℝ}
    (H : InverseHypotheses z F hg γ) {f u u' : M → ℝ} {B : M → X} {q q' : Covector M}

local notation "ν" => volumeMeasure hg

include H

/-- The bounds of a normalized solution by its inputs. -/
theorem normalized_bounds (hf : MemLp f rE ν) (hB : MemLp B sE ν)
    (h : NormalizedSolution F hg f B u q) :
    eLpNorm (covectorLength g q) sE ν ≤
        ENNReal.ofReal (inverseCost 2) * (eLpNorm f rE ν + eLpNorm B sE ν) ∧
      eLpNorm u pE ν ≤ ENNReal.ofReal valueCost * eLpNorm (covectorLength g q) sE ν := by
  have hs : (14/9:ℝ) ∈ exponents := by simp [exponents]
  have hq : MemLp (covectorLength g q) (ENNReal.ofReal (14/9)) ν := by
    rw [ofReal_sE]
    exact h.gradient
  have h₁ := (leaf_inverse_weak z F hg one_le_two H.comparable H.margin_le H.flux (.inr rfl)
    (fun _ => H.rotation) hs hs (by
      rw [source_values.1,ofReal_rE]
      exact hf) (by
      rw [ofReal_sE]
      exact hB) h.weak hq h.equation).2
  have h₂ := (leaf_sobolev z one_le_two H.comparable (by norm_num) (by norm_num) h.weak hq
    one_le_pE (ENNReal.div_ne_top (by norm_num) (by norm_num)) h.value).2
  rw [source_values.1,ofReal_rE,ofReal_sE] at h₁
  rw [gain_values.2.2,ofReal_pE,ofReal_sE] at h₂
  exact ⟨h₁,h₂⟩

/-- The pairing of the gradient with a compact smooth test is integrable. -/
theorem normalized_integrable (hf : MemLp f rE ν) (hB : MemLp B sE ν)
    (h : NormalizedSolution F hg f B u q) {φ : M → ℝ} (hφ : Green.Test univ ∞ φ) :
    Integrable (pair g q (mvfderiv I φ)) ν :=
  ((LeafInverse.coordinate_source z F hg one_le_two H.comparable (.inr rfl)
    (fun _ => H.rotation) (p := 14/9) (by simp [exponents]) (by
      rw [source_values.1,ofReal_rE]
      exact hf) (by
      rw [ofReal_sE]
      exact hB) (LeafInverse.coords_weak z h.weak)).2.2.2.2.2 φ hφ).1

/-- The normalized solution is unique, and so is its gradient. -/
theorem normalized_unique (hf : MemLp f rE ν) (hB : MemLp B sE ν)
    (h : NormalizedSolution F hg f B u q) (h' : NormalizedSolution F hg f B u' q') :
    u' =ᵐ[ν] u ∧ ∀ᵐ x ∂ν, q' x = q x := by
  haveI : T2Space M := GlobalChart.hausdorff z
  have hw := Recovery.weak_shift h'.weak h.weak (-1)
  have hb : MemLp (covectorLength g (Recovery.shift (-1) q' q)) sE ν :=
    (h'.gradient.add (h.gradient.const_mul |(-1:ℝ)|)).mono'
      (Recovery.shift_measurable h'.weak h.weak (-1)) (.of_forall fun x =>
        (Real.norm_of_nonneg (Real.sqrt_nonneg _)).le.trans (Recovery.length_shift hg (-1) q' q x))
  have hv : MemLp (fun x => u' x + -1 * u x) pE ν := h'.value.add (h.value.const_mul (-1))
  have he : LeafEquation F hg 1 (Recovery.shift (-1) q' q) 0 0 := fun φ hφ => by
    simp only [Recovery.pair_shift]
    rw [integral_add (normalized_integrable H hf hB h' hφ)
      ((normalized_integrable H hf hB h hφ).const_mul (-1)),integral_const_mul,h'.equation φ hφ,
      h.equation φ hφ]
    simp
  obtain ⟨b₁,b₂⟩ := normalized_bounds H (f := 0) (B := 0) MemLp.zero MemLp.zero ⟨hw,hv,hb,he⟩
  rw [eLpNorm_zero,eLpNorm_zero,add_zero,mul_zero] at b₁
  rw [nonpos_iff_eq_zero.mp b₁,mul_zero] at b₂
  have hu : u' =ᵐ[ν] u := ((eLpNorm_eq_zero_iff hv.1 pE_ne).mp (nonpos_iff_eq_zero.mp b₂)).mono
    fun x hx => by
      have h₀ : u' x + -1 * u x = 0 := hx
      linarith
  refine ⟨hu,?_⟩
  have h₁ := h'.weak.unique_of_ae h.weak (by rwa [Measure.restrict_univ])
  rwa [Measure.restrict_univ] at h₁

omit H in
/-- A smooth solution with finite norms is a normalized solution. -/
theorem classical_normalized [T2Space M] {w G : M → ℝ} {G₂ : Fin 3 → M → ℝ}
    (hw : ContMDiff I ℝ₀ ∞ w) (hG : ContMDiff I ℝ₀ ∞ G) (hG₂ : ∀ l, ContMDiff I ℝ₀ ∞ (G₂ l))
    (he : ∀ x, laplacian hg w x = G x + ∑ l, mvfderiv I (G₂ l) x (F.e x l))
    (hv : MemLp w pE ν) (hd : MemLp (hg.differentialNorm w) sE ν) :
    NormalizedSolution F hg G (fun x => WithLp.toLp 2 fun l => G₂ l x) w (mvfderiv I w) where
  weak := LeafHessian.classical_differential hg hw
  value := hv
  gradient := by
    rw [LeafHessian.length_differential hg]
    exact hd
  equation := ProductSlab.WeakEquation.leaf_equation F hg hw hG hG₂ he

omit H in
/-- The frame input is measured by the sum of the norms of its components. -/
theorem flux_input_le {G₂ : Fin 3 → M → ℝ} (hG₂ : ∀ l, Continuous (G₂ l)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => (WithLp.toLp 2 fun l => G₂ l x : X)) p ν ≤ ∑ l, eLpNorm (G₂ l) p ν := by
  refine le_trans (le_of_eq ?_) (ProductSlab.ProductSource.array_norm_le (hg := hg) hG₂ hp)
  refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  rw [← DivCurl.arrayNorm_eq,Real.norm_of_nonneg (DivCurl.arrayNorm_nonneg _)]

end Curvature.Connection.Temporal.Improvement
