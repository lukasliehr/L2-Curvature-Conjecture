import Curvature.LeafHessian.Dual
import Curvature.LeafHessian.Frame
import Curvature.LeafInverse.Sobolev

/-!
# Divergence equations for compact functions on a leaf

For `st:a25-leaf-inverse:hessians`. A compact smooth function `ζ` with `Δ_g ζ = div_g(∑ B_i e_i)`
satisfies `‖dζ‖_p ≤ C ‖B‖_p` for `p = 3/2, 2, 3`. The exponents `2` and `3` belong to the leaf
inverse, and the dual estimate gives the exponent `3/2` in the global chart. The Sobolev inequality
for `w²` at the exponent `3/2` gives `‖w‖₆² ≤ C ‖w‖₃ ‖dw‖₃`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LeafHessian
open Elliptic.Flat (cost cost_nonneg exponents grad margin SameDivergence)
open GlobalChart (metric)
open Green (covectorLength)
open Harmonic (X volumeMeasure)
open LeafInverse
open MetricWeights (Comparable)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem ofReal_three_halves : ENNReal.ofReal (3/2) = 3/2 := by
  rw [ENNReal.ofReal_div_of_pos two_pos,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]

/-- The constant of the estimate for compact functions. -/
def compactCost : ℝ := inverseCost 2 + 128 * cost 3

theorem compactCost_ge_one : 1 ≤ compactCost :=
  le_add_of_le_of_nonneg (inverseCost_ge_one 2) (mul_nonneg (by norm_num) (cost_nonneg 3))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} (z : Diffeomorph I I M X ∞) (F : Frame g) (hg : IsRiemannian I g)
    {γ : ℝ} {ζ w : M → ℝ} {B : M → X}

omit [T2Space M] in
theorem compact_memLp {G : Type*} [NormedAddCommGroup G] {f : M → G} (hf : Continuous f)
    (hk : HasCompactSupport f) (p : ℝ≥0∞) : MemLp f p (volumeMeasure hg) := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties b₃).1
  exact hf.memLp_of_hasCompactSupport hk

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold I ∞ M] in
theorem length_support (hk : HasCompactSupport ζ) :
    HasCompactSupport (covectorLength g (mvfderiv I ζ)) := by
  refine hk.mono' (Function.support_subset_iff'.mpr fun x hx => ?_)
  have he : mvfderiv I ζ x = 0 := by
    have h := notMem_tsupport_iff_eventuallyEq.mp hx
    exact (h.mfderiv_eq («I» := I) (I' := ℝ₀)).trans (mvfderiv_const («I» := I) (0 : ℝ))
  simp [covectorLength,he]

section Divergence

variable (hc : Comparable (metric g z) 2) (hγ : γ ≤ margin)
    (hm : eLpNorm (fluxError z g) ⊤ volume ≤ ENNReal.ofReal γ)
    (hζ : ContMDiff I ℝ₀ ∞ ζ) (hk : HasCompactSupport ζ) (hB : Continuous B)
    (hBk : HasCompactSupport B) (he : LeafEquation F hg 0 (mvfderiv I ζ) 0 B)
include hc hγ hm hζ hk hB hBk he

omit [T2Space M] in
/-- The endpoint `3/2`. -/
theorem compact_three_halves :
    eLpNorm (covectorLength g (mvfderiv I ζ)) (ENNReal.ofReal (3/2)) (volumeMeasure hg) ≤
      ENNReal.ofReal (128 * cost 3) *
        eLpNorm B (ENNReal.ofReal (3/2)) (volumeMeasure hg) := by
  have hs : ContDiff ℝ ∞ (ζ ∘ z.symm) := contMDiff_iff_contDiff.mp (hζ.comp z.symm.contMDiff)
  have hsk : HasCompactSupport (ζ ∘ z.symm) := hk.comp_homeomorph z.symm.toHomeomorph
  have hd := coords_differential z hζ
  have hS : Continuous (fieldSource z F B) :=
    (MetricWeights.weight_continuous (GlobalChart.riemannian z hg)).smul
      (continuous_finsetSum _ fun i _ => (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        hB).comp z.symm.continuous).smul (ReferenceLapse.push_continuous z _ (F.regular_one i)))
  have hSk : HasCompactSupport (fieldSource z F B) :=
    (hBk.comp_homeomorph z.symm.toHomeomorph).mono fun y hy h₀ => hy (by
      have h₁ : B (z.symm y) = 0 := h₀
      simp [fieldSource,h₁])
  have hq := (leafEquation_iff z F hg 0 (mvfderiv I ζ) 0 B).mp he
  have hd' : SameDivergence (fun y => grad (ζ ∘ z.symm) y +
      fluxError z g y (grad (ζ ∘ z.symm) y)) (fieldSource z F B) := by
    intro φ hφ hφk
    have h := hq φ hφ hφk
    have h₁ : ∫ y, scalarSource z F hg 0 0 B y * φ y = 0 := by simp [scalarSource]
    rw [h₁,neg_zero,zero_add,show flux z g (mvfderiv I ζ) = _ from funext (flux_split z _),
      hd] at h
    exact h
  have hp : (1:ℝ) ≤ 3/2 := by norm_num
  have h₁ := perturbed_estimate hs hsk hS hSk (fluxError_continuous z hg) (fluxError_ae z hγ hm) hd'
  have h₂ := (coords_norms z hg one_le_two hc (mvfderiv I ζ) (ENNReal.one_le_ofReal.mpr hp)).2
  have h₃ := (fieldSource_mem z F hg one_le_two hc hp (compact_memLp hg hB hBk _)).2
  rw [hd] at h₂
  refine h₂.trans ((mul_le_mul_right (h₁.trans (mul_le_mul_right h₃ _)) _).trans (le_of_eq ?_))
  have hn := cost_nonneg 3
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The divergence estimate at the three exponents of the Hessian bounds. -/
theorem compact_estimate {p : ℝ≥0∞} (hp : p = 3/2 ∨ p = 2 ∨ p = 3) :
    eLpNorm (covectorLength g (mvfderiv I ζ)) p (volumeMeasure hg) ≤
      ENNReal.ofReal compactCost * eLpNorm B p (volumeMeasure hg) := by
  have h₀ := (inverseCost_ge_one 2).trans' zero_le_one
  have h₁ : 0 ≤ 128 * cost 3 := mul_nonneg (by norm_num) (cost_nonneg 3)
  have key (r : ℝ) (hr : r ∈ exponents) :
      eLpNorm (covectorLength g (mvfderiv I ζ)) (ENNReal.ofReal r) (volumeMeasure hg) ≤
        ENNReal.ofReal compactCost * eLpNorm B (ENNReal.ofReal r) (volumeMeasure hg) := by
    have h := (leaf_inverse_weak z F hg one_le_two hc hγ hm (Or.inl rfl)
      (fun h => absurd h zero_ne_one) hr hr MemLp.zero (compact_memLp hg hB hBk _)
      (classical_differential hg hζ) (compact_memLp hg (length_continuous hg hζ)
        (length_support hk) _) he).2
    rw [eLpNorm_zero,zero_add] at h
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right h₁)) _)
  rcases hp with rfl | rfl | rfl
  · rw [← ofReal_three_halves]
    exact (compact_three_halves z F hg hc hγ hm hζ hk hB hBk he).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left h₀)) _)
  · simpa only [ENNReal.ofReal_ofNat] using key 2 (by simp [exponents])
  · simpa only [ENNReal.ofReal_ofNat] using key 3 (by simp [exponents])

end Divergence

include F in
/-- The interpolation `‖w‖₆² ≤ C ‖w‖₃ ‖dw‖₃` for compact smooth functions. -/
theorem compact_interpolation (hc : Comparable (metric g z) 2) (hw : ContMDiff I ℝ₀ ∞ w)
    (hk : HasCompactSupport w) : eLpNorm w 6 (volumeMeasure hg) ^ 2 ≤
      ENNReal.ofReal (32 * gainCost (3/2)) * (eLpNorm w 3 (volumeMeasure hg) *
        eLpNorm (covectorLength g (mvfderiv I w)) 3 (volumeMeasure hg)) := by
  let y := fun x => w x * w x
  have hy : ContMDiff I ℝ₀ ∞ y := hw.mul hw
  have hyk : HasCompactSupport y := hk.mul_right
  have hl (x : M) : covectorLength g (mvfderiv I y) x =
      2 * (|w x| * covectorLength g (mvfderiv I w) x) := by
    rw [length_along F hg,length_along F hg]
    have h (i : Fin 3) : along F i y x ^ 2 = (2 * w x) ^ 2 * along F i w x ^ 2 := by
      rw [show along F i y x = _ from along_mul F (hw.mdifferentiable (by simp) x)
        (hw.mdifferentiable (by simp) x) i]
      ring
    simp only [h,← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_mul,abs_two,mul_assoc]
  have hs := (leaf_sobolev z one_le_two hc (p := 3/2) (by norm_num) (by norm_num)
    (classical_differential hg hy) (compact_memLp hg (length_continuous hg hy)
      (length_support hyk) _) (s := 2) (by norm_num) (by norm_num)
    (compact_memLp hg hy.continuous hyk _)).2
  rw [gain_values.2.1,ENNReal.ofReal_ofNat,ofReal_three_halves] at hs
  haveI : ENNReal.HolderTriple 3 3 (3/2) :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have h₁ : eLpNorm (covectorLength g (mvfderiv I y)) (3/2) (volumeMeasure hg) ≤
      ENNReal.ofReal 2 * (eLpNorm w 3 (volumeMeasure hg) *
        eLpNorm (covectorLength g (mvfderiv I w)) 3 (volumeMeasure hg)) := by
    have hp := eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 3) (r := 3/2)
      (length_continuous hg hw).aestronglyMeasurable (μ := volumeMeasure hg)
      hw.continuous.norm.aestronglyMeasurable
    rw [eLpNorm_norm] at hp
    refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _)
      (mul_le_mul_right hp _)
    rw [hl,Real.norm_of_nonneg (mul_nonneg zero_le_two
      (mul_nonneg (abs_nonneg _) (Frame.length_nonneg _ _)))]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
  have h₂ : eLpNorm y 3 (volumeMeasure hg) = eLpNorm w 6 (volumeMeasure hg) ^ 2 := by
    have h := eLpNorm_norm_rpow (p := 3) (μ := volumeMeasure hg) w (q := 2) two_pos
    rw [ENNReal.ofReal_ofNat,show (3:ℝ≥0∞) * 2 = 6 by norm_num,ENNReal.rpow_ofNat] at h
    rw [← h]
    refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
    rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg ‖w x‖),norm_mul,sq]
  have hG := gainCost_nonneg (3/2)
  rw [← h₂]
  refine hs.trans ((mul_le_mul_right h₁ _).trans (le_of_eq ?_))
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end Curvature.LeafHessian
