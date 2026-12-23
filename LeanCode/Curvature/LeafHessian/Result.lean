import Curvature.LeafHessian.Cutoff
import Curvature.LeafHessian.Data

/-!
# Uniform scalar Hessian and gradient regularity

`st:a25-leaf-inverse:hessians`. The cut derivatives `χ e_j u` solve divergence equations whose
sources contain `χ Δ_g u`, `dχ du` and `χ A du`. Hölder's inequality closes the bounds at `3/2`
and `2`. At the exponent `3` the interpolation `‖χ du‖₆² ≤ C ‖χ du‖₃ ‖d(χ du)‖₃` absorbs the term
with the rotation array. The constant depends only on `K_ℓ`, and in particular it is chosen before
the admissible family of Euclidean constants.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LeafHessian
open Elliptic.Flat (exponents margin source source_values)
open GlobalChart (metric)
open Green (covectorLength pair)
open Harmonic (X laplacian volumeMeasure)
open LeafInverse
open MetricWeights (Comparable)
open ReferenceLapse (cutoff cutoff_smooth cutoff_range cutoff_compact)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

/-- The constant of the divergence estimate for the array `(e_i (χ e_j u))`. -/
def cutCost : ℝ := 135 * compactCost

theorem cutCost_ge_one : 1 ≤ cutCost := by
  have := compactCost_ge_one
  unfold cutCost
  linarith

/-- The constant of the direct estimates at the exponents `3/2` and `2`. -/
def firstCost (K : ℝ) : ℝ := cutCost * (1 + cutoffCost + K) + K

/-- The constant of the interpolation inequality. -/
def interpolationCost : ℝ := 32 * gainCost (3/2)

/-- The constant of the estimate at the exponent `3`. -/
def secondCost (K : ℝ) : ℝ := 3 * cutCost * (1 + cutoffCost) +
  14 * cutCost^2 * K^2 * interpolationCost + 5 * K^2 * interpolationCost

/-- The constant of the Hessian estimates. It depends only on `K_ℓ`. -/
def hessianCost (K : ℝ) : ℝ :=
  2 * firstCost K * (1 + inverseCost 2) + inverseCost 2 + 2 * secondCost K

theorem interpolationCost_nonneg : 0 ≤ interpolationCost :=
  mul_nonneg (by norm_num) (gainCost_nonneg _)

theorem secondCost_nonneg (K : ℝ) : 0 ≤ secondCost K := by
  have h₁ := cutCost_ge_one.trans' zero_le_one
  have h₂ := cutoffCost_nonneg
  have h₃ := interpolationCost_nonneg
  unfold secondCost
  positivity

theorem firstCost_ge_one {K : ℝ} (hK : 0 ≤ K) : 1 ≤ firstCost K := by
  have h₁ := cutCost_ge_one
  have h₂ := cutoffCost_nonneg
  unfold firstCost
  nlinarith [mul_nonneg (zero_le_one.trans h₁) (add_nonneg h₂ hK)]

theorem hessianCost_ge_one {K : ℝ} (hK : 0 ≤ K) : 1 ≤ hessianCost K := by
  have h₁ := firstCost_ge_one hK
  have h₂ := inverseCost_ge_one 2
  have h₃ := secondCost_nonneg K
  unfold hessianCost
  nlinarith

/-- The absorption at the exponent `3`. -/
theorem absorb {N W P Q R K : ℝ} (hN : 0 ≤ N) (hR : 0 ≤ R) (h₁ : N ≤ P + Q * W)
    (h₂ : W^2 ≤ R * N) : N + K * W ≤ 3 * P + 3/2 * Q^2 * R + 1/2 * K^2 * R := by
  have key (c : ℝ) : c * W ≤ (c^2 * R + N) / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg c),sq_nonneg (c^2 * R - N)]
  linarith [key Q,key K]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} (z : Diffeomorph I I M X ∞) (F : Frame g) (hg : IsRiemannian I g)
    {K γ : ℝ} {u χ : M → ℝ}

section Pieces

variable (hu : ContMDiff I ℝ₀ ∞ u)
include hu

theorem laplacian_measurable : AEStronglyMeasurable (laplacian hg u) (volumeMeasure hg) :=
  (laplacian_continuous hg hu).aestronglyMeasurable

/-- The three terms of the cut source. -/
theorem cutSource_norm (hχ : ContMDiff I ℝ₀ ∞ χ) (hr : ∀ x, χ x ∈ Icc (0:ℝ) 1) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : eLpNorm (cutSource F hg χ u) p (volumeMeasure hg) ≤
      eLpNorm (laplacian hg u) p (volumeMeasure hg) +
        eLpNorm (fun x => covectorLength g (mvfderiv I χ) x * covectorLength g (mvfderiv I u) x) p
          (volumeMeasure hg) +
        eLpNorm (fun x => F.rotationSize hg x * (|χ x| * covectorLength g (mvfderiv I u) x)) p
          (volumeMeasure hg) := by
  have h₁ := length_continuous hg hu
  have h₂ := length_continuous hg hχ
  have h₃ := (hχ.continuous.mul (laplacian_continuous hg hu)).abs
  have h₄ := (rotationSize_continuous F hg).mul (hχ.continuous.abs.mul h₁)
  refine (eLpNorm_add_le (h₃.add (h₂.mul h₁)).aestronglyMeasurable h₄.aestronglyMeasurable
    hp).trans (add_le_add_left ((eLpNorm_add_le h₃.aestronglyMeasurable
      (h₂.mul h₁).aestronglyMeasurable hp).trans (add_le_add_left (eLpNorm_mono fun x => ?_) _)) _)
  change ‖|χ x * laplacian hg u x|‖ ≤ _
  rw [Real.norm_eq_abs,abs_abs,abs_mul,abs_of_nonneg (hr x).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hr x).2

/-- The cut total quantity in terms of its two pieces. -/
theorem cutTotal_norm (hχ : ContMDiff I ℝ₀ ∞ χ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (cutTotal F hg χ u) p (volumeMeasure hg) ≤
      eLpNorm (cutSecond F χ u) p (volumeMeasure hg) +
        eLpNorm (fun x => F.rotationSize hg x * (|χ x| * covectorLength g (mvfderiv I u) x)) p
          (volumeMeasure hg) :=
  eLpNorm_add_le (cutSecond_continuous F hg hu hχ).aestronglyMeasurable
    ((rotationSize_continuous F hg).mul (hχ.continuous.abs.mul
      (length_continuous hg hu))).aestronglyMeasurable hp

/-- The product with the rotation array. -/
theorem rotation_product (hχ : ContMDiff I ℝ₀ ∞ χ) (hr : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (p q r : ℝ≥0∞) [ENNReal.HolderTriple q r p]
    (hA : eLpNorm (F.rotationSize hg) q (volumeMeasure hg) ≤ ENNReal.ofReal K) :
    eLpNorm (fun x => F.rotationSize hg x * (|χ x| * covectorLength g (mvfderiv I u) x)) p
      (volumeMeasure hg) ≤
        ENNReal.ofReal K * eLpNorm (covectorLength g (mvfderiv I u)) r (volumeMeasure hg) := by
  refine (product_norm hg (rotationSize_continuous F hg) (hχ.continuous.abs.mul
    (length_continuous hg hu)) q r p).trans (mul_le_mul' hA (eLpNorm_mono fun x => ?_))
  change ‖|χ x| * covectorLength g (mvfderiv I u) x‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_abs,abs_of_nonneg (hr x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hr x).2

end Pieces

section Direct

variable [T2Space M] (hu : ContMDiff I ℝ₀ ∞ u) (hc : Comparable (metric g z) 2) (hγ : γ ≤ margin)
    (hm : eLpNorm (fluxError z g) ⊤ volume ≤ ENNReal.ofReal γ) (hK : 0 ≤ K)
include hu hc hγ hm hK

/-- The direct estimate when `A` and `du` have complementary norms. -/
theorem total_direct {p q r : ℝ≥0∞} [ENNReal.HolderTriple q r p] (hp : p = 3/2 ∨ p = 2)
    (hq : 3 ≤ q) (hA : eLpNorm (F.rotationSize hg) q (volumeMeasure hg) ≤ ENNReal.ofReal K) :
    eLpNorm (total F hg u) p (volumeMeasure hg) ≤ ENNReal.ofReal (firstCost K) *
      (eLpNorm (laplacian hg u) p (volumeMeasure hg) +
        eLpNorm (covectorLength g (mvfderiv I u)) r (volumeMeasure hg)) := by
  have hp₁ : 1 ≤ p := by
    rcases hp with rfl | rfl
    · rw [← ofReal_three_halves]
      exact ENNReal.one_le_ofReal.mpr (by norm_num)
    · norm_num
  have hC := cutCost_ge_one.trans' zero_le_one
  have hκ := cutoffCost_nonneg
  refine total_norm z F hg hu fun m => ?_
  have hρ : (1:ℝ) ≤ m+1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hχ := cutoff_smooth z ((m:ℝ)+1)
  have hr := cutoff_range z ((m:ℝ)+1)
  set a := eLpNorm (laplacian hg u) p (volumeMeasure hg)
  set b := eLpNorm (covectorLength g (mvfderiv I u)) r (volumeMeasure hg)
  have h₁ := rotation_product F hg hu hχ hr p q r hA
  have h₂ : eLpNorm (fun x => covectorLength g (mvfderiv I (cutoff z ((m:ℝ)+1))) x *
      covectorLength g (mvfderiv I u) x) p (volumeMeasure hg) ≤ ENNReal.ofReal cutoffCost * b :=
    (product_norm hg (length_continuous hg hχ) (length_continuous hg hu) q r p).trans
      (mul_le_mul_left (cutoff_norm z hg hc hρ hq) _)
  have h₃ := (cutSource_norm F hg hu hχ hr hp₁).trans
    (add_le_add (add_le_add_right h₂ _) h₁)
  have h₄ := cutSecond_norm z F hg hu hχ (cutoff_compact z (zero_lt_one.trans_le hρ)) hc hγ hm
    (hp.imp_right Or.inl)
  refine (cutTotal_norm F hg hu hχ hp₁).trans ((add_le_add (h₄.trans (mul_le_mul_right h₃ _))
    h₁).trans ?_)
  have h₅ : a + ENNReal.ofReal cutoffCost * b + ENNReal.ofReal K * b ≤
      ENNReal.ofReal (1 + cutoffCost + K) * (a + b) := by
    rw [ENNReal.ofReal_add (by positivity) hK,ENNReal.ofReal_add zero_le_one hκ,ENNReal.ofReal_one]
    calc _ ≤ (a + b) + ENNReal.ofReal cutoffCost * (a + b) + ENNReal.ofReal K * (a + b) := by
          gcongr <;> simp
      _ = _ := by ring
  calc _ ≤ ENNReal.ofReal cutCost * (ENNReal.ofReal (1 + cutoffCost + K) * (a + b)) +
        ENNReal.ofReal K * (a + b) :=
        add_le_add (mul_le_mul_right h₅ _) (mul_le_mul_right le_add_self _)
    _ = _ := by
        have h₆ : 0 ≤ cutCost * (1 + cutoffCost + K) := by positivity
        rw [firstCost,ENNReal.ofReal_add h₆ hK,ENNReal.ofReal_mul hC]
        ring

include F in
omit hK in
/-- The gradient bound `‖du‖₆ ≤ C ‖Δ_g u‖₂`. -/
theorem gradient_six (hd : MemLp (covectorLength g (mvfderiv I u)) 2 (volumeMeasure hg))
    (hh : MemLp (laplacian hg u) 2 (volumeMeasure hg)) :
    eLpNorm (covectorLength g (mvfderiv I u)) 6 (volumeMeasure hg) ≤
      ENNReal.ofReal (inverseCost 2) * eLpNorm (laplacian hg u) 2 (volumeMeasure hg) := by
  have he : LeafEquation F hg 0 (mvfderiv I u) (laplacian hg u) 0 := by
    refine (leafEquation_scalar F hg 0 _ _).mpr fun φ hφ => ?_
    obtain ⟨hs,hk⟩ := (Green.test_univ φ).mp hφ
    rw [← (laplacian_pairing hg hu hs hk).2.2,← integral_neg]
    exact integral_congr_ae (.of_forall fun x => neg_mul _ _)
  have h₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have h₆ : ENNReal.ofReal 6 = 6 := ENNReal.ofReal_ofNat 6
  have h := (leaf_inverse_weak z F hg one_le_two hc hγ hm (Or.inl rfl)
    (fun h => absurd h zero_ne_one) (p := 6) (r := 2) (by simp [exponents]) (by simp [exponents])
    (by rwa [source_values.2.2.2,h₂]) MemLp.zero (classical_differential hg hu)
    (by rwa [h₂]) he).2
  rwa [eLpNorm_zero,add_zero,source_values.2.2.2,h₂,h₆] at h

omit hγ hm hK in
/-- Interpolation for the cut gradient. -/
theorem cut_six (hχ : ContMDiff I ℝ₀ ∞ χ) (hk : HasCompactSupport χ)
    (hr : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    eLpNorm (fun x => |χ x| * covectorLength g (mvfderiv I u) x) 6 (volumeMeasure hg) ^ 2 ≤
      ENNReal.ofReal (9 * interpolationCost) *
        (eLpNorm (covectorLength g (mvfderiv I u)) 3 (volumeMeasure hg) *
          eLpNorm (cutSecond F χ u) 3 (volumeMeasure hg)) := by
  set Y := eLpNorm (covectorLength g (mvfderiv I u)) 3 (volumeMeasure hg) *
    eLpNorm (cutSecond F χ u) 3 (volumeMeasure hg)
  have hv (j : Fin 3) := cutDerivative_smooth F hg hu hχ j
  have h₁ (j : Fin 3) : eLpNorm (cutDerivative F χ u j) 6 (volumeMeasure hg) ^ (2:ℝ) ≤
      ENNReal.ofReal interpolationCost * Y := by
    rw [ENNReal.rpow_ofNat]
    refine (compact_interpolation z F hg hc (hv j) hk.mul_right).trans
      (mul_le_mul_right (mul_le_mul' (eLpNorm_mono fun x => ?_) (eLpNorm_mono fun x => ?_)) _)
    · change ‖χ x * along F j u x‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (hr x).1,Real.norm_of_nonneg (Frame.length_nonneg _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hr x).2).trans (along_le F hg u j x)
    · rw [Real.norm_of_nonneg (Frame.length_nonneg _ _),
        Real.norm_of_nonneg (show 0 ≤ cutSecond F χ u x from F.secondSize_nonneg _ _)]
      exact F.second_length hg (fun j => mvfderiv I (cutDerivative F χ u j)) j x
  have h₂ : eLpNorm (fun x => |χ x| * covectorLength g (mvfderiv I u) x) 6 (volumeMeasure hg) ≤
      ∑ j, eLpNorm (cutDerivative F χ u j) 6 (volumeMeasure hg) := by
    have h₃ : eLpNorm (fun x => |χ x| * covectorLength g (mvfderiv I u) x) 6 (volumeMeasure hg) ≤
        eLpNorm (∑ j, fun x => ‖cutDerivative F χ u j x‖) 6 (volumeMeasure hg) :=
      eLpNorm_mono fun x => by
        rw [Finset.sum_apply,Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
          (Frame.length_nonneg _ _))]
        refine le_trans ?_ (le_abs_self _)
        refine (mul_le_mul_of_nonneg_left (F.length_le hg (mvfderiv I u) x)
          (abs_nonneg _)).trans_eq ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (abs_mul _ _).symm
    refine h₃.trans ((eLpNorm_sum_le (fun j _ => (hv j).continuous.norm.aestronglyMeasurable)
      (by norm_num)).trans (le_of_eq ?_))
    exact Finset.sum_congr rfl fun j _ => eLpNorm_norm _
  rw [← ENNReal.rpow_ofNat]
  refine (ENNReal.rpow_le_rpow h₂ zero_le_two).trans
    ((ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ one_le_two).trans ?_)
  refine (mul_le_mul_right (Finset.sum_le_sum fun j _ => h₁ j) _).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show (2:ℝ) - 1 = 1 by norm_num,ENNReal.rpow_one,← mul_assoc,← mul_assoc,
    show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by rw [ENNReal.ofReal_ofNat]; rfl,
    ← ENNReal.ofReal_mul zero_le_three,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The estimate at the exponent `3` with absorption of the term with the rotation array. -/
theorem total_three (hA : eLpNorm (F.rotationSize hg) 6 (volumeMeasure hg) ≤ ENNReal.ofReal K)
    (hh : MemLp (laplacian hg u) 3 (volumeMeasure hg))
    (hd : MemLp (covectorLength g (mvfderiv I u)) 3 (volumeMeasure hg)) :
    eLpNorm (total F hg u) 3 (volumeMeasure hg) ≤ ENNReal.ofReal (secondCost K) *
      (eLpNorm (laplacian hg u) 3 (volumeMeasure hg) +
        eLpNorm (covectorLength g (mvfderiv I u)) 3 (volumeMeasure hg)) := by
  have hC := cutCost_ge_one.trans' zero_le_one
  have hκ := cutoffCost_nonneg
  have hS := interpolationCost_nonneg
  haveI : ENNReal.HolderTriple 6 6 3 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  refine total_norm z F hg hu fun m => ?_
  have hρ : (1:ℝ) ≤ m+1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hχ := cutoff_smooth z ((m:ℝ)+1)
  have hr := cutoff_range z ((m:ℝ)+1)
  have hk := cutoff_compact z (zero_lt_one.trans_le hρ)
  set χ := cutoff z ((m:ℝ)+1)
  have cw := hχ.continuous.abs.mul (length_continuous hg hu)
  set a := eLpNorm (laplacian hg u) 3 (volumeMeasure hg)
  set b := eLpNorm (covectorLength g (mvfderiv I u)) 3 (volumeMeasure hg)
  set N := eLpNorm (cutSecond F χ u) 3 (volumeMeasure hg) with hN
  set W := eLpNorm (fun x => |χ x| * covectorLength g (mvfderiv I u) x) 6 (volumeMeasure hg) with hW
  have fa : a ≠ ⊤ := hh.2.ne
  have fb : b ≠ ⊤ := hd.2.ne
  have fN : N ≠ ⊤ := (compact_memLp hg (cutSecond_continuous F hg hu hχ)
    (cutSecond_support F hk) 3).2.ne
  have fW : W ≠ ⊤ := (compact_memLp hg cw
    ((hk.comp_left (g := fun t : ℝ => |t|) abs_zero).mul_right) 6).2.ne
  have h₁ : eLpNorm (fun x => F.rotationSize hg x *
      (|χ x| * covectorLength g (mvfderiv I u) x)) 3 (volumeMeasure hg) ≤ ENNReal.ofReal K * W :=
    (product_norm hg (rotationSize_continuous F hg) cw 6 6 3).trans (mul_le_mul_left hA _)
  have h₂ : eLpNorm (fun x => covectorLength g (mvfderiv I χ) x *
      covectorLength g (mvfderiv I u) x) 3 (volumeMeasure hg) ≤ ENNReal.ofReal cutoffCost * b :=
    (product_norm hg (length_continuous hg hχ) (length_continuous hg hu) ⊤ 3 3).trans
      (mul_le_mul_left (cutoff_norm z hg hc hρ le_top) _)
  have h₃ : N ≤ ENNReal.ofReal cutCost *
      (a + ENNReal.ofReal cutoffCost * b + ENNReal.ofReal K * W) :=
    (cutSecond_norm z F hg hu hχ hk hc hγ hm (Or.inr (Or.inr rfl))).trans (mul_le_mul_right
      ((cutSource_norm F hg hu hχ hr (by norm_num)).trans
        (add_le_add (add_le_add_right h₂ _) h₁)) _)
  have h₄ := cut_six z F hg hu hc hχ hk hr
  -- the same inequalities for real numbers
  have fKW : ENNReal.ofReal K * W ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top fW
  have fκb : ENNReal.ofReal cutoffCost * b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top fb
  have r₁ : N.toReal ≤ cutCost * (a.toReal + cutoffCost * b.toReal) + cutCost * K * W.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨fa,fκb⟩,fKW⟩)) h₃
    rw [ENNReal.toReal_mul,ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨fa,fκb⟩) fKW,
      ENNReal.toReal_add fa fκb,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,
      ENNReal.toReal_ofReal hκ,ENNReal.toReal_ofReal hK] at h
    linarith
  have r₂ : W.toReal^2 ≤ 9 * interpolationCost * b.toReal * N.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top fb fN)) h₄
    rw [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at h
    linarith
  have ha₀ : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hb₀ : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  have r₃ := absorb (K := K) (N := N.toReal) ENNReal.toReal_nonneg
    (R := 9 * interpolationCost * b.toReal) (by positivity) r₁ r₂
  have r₄ : N.toReal + K * W.toReal ≤ secondCost K * (a.toReal + b.toReal) := by
    refine r₃.trans ?_
    have q₁ : 0 ≤ cutCost * b.toReal := by positivity
    have q₂ : 0 ≤ cutCost * cutoffCost * a.toReal := by positivity
    have q₃ : 0 ≤ cutCost^2 * K^2 * interpolationCost * b.toReal := by positivity
    have q₄ : 0 ≤ cutCost^2 * K^2 * interpolationCost * a.toReal := by positivity
    have q₅ : 0 ≤ K^2 * interpolationCost * b.toReal := by positivity
    have q₆ : 0 ≤ K^2 * interpolationCost * a.toReal := by positivity
    unfold secondCost
    linarith
  refine (cutTotal_norm F hg hu hχ (by norm_num)).trans ((add_le_add_right h₁ _).trans ?_)
  change N + ENNReal.ofReal K * W ≤ _
  rw [← ENNReal.ofReal_toReal fN,← ENNReal.ofReal_toReal fW,← ENNReal.ofReal_toReal fa,
    ← ENNReal.ofReal_toReal fb,← ENNReal.ofReal_mul hK,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hK ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_add ha₀ hb₀,← ENNReal.ofReal_mul (secondCost_nonneg K)]
  exact ENNReal.ofReal_le_ofReal r₄

end Direct

section Theorem

omit [SecondCountableTopology M] in
/-- The two forms of the equation `Δ_g u = h` for smooth `h`. -/
theorem laplacian_iff [SecondCountableTopology M] [T2Space M] {h : M → ℝ}
    (hu : ContMDiff I ℝ₀ ∞ u) (hh : Continuous h) : (∀ x, laplacian hg u x = h x) ↔
      ∀ φ : M → ℝ, ContMDiff I ℝ₀ ∞ φ → HasCompactSupport φ →
        ∫ x, pair g (mvfderiv I u) (mvfderiv I φ) x ∂volumeMeasure hg =
          -∫ x, h x * φ x ∂volumeMeasure hg := by
  have h₁ := poisson_iff hg hu hh.neg
  simp only [Pi.neg_apply,neg_mul,integral_neg,neg_inj] at h₁
  exact h₁.symm

include z in
/-- The estimates with the explicit constant for `h = Δ_g u`. -/
theorem hessian_estimates {R β : ℝ} {N : ℝ → ℝ} (ht : Tolerances N γ β)
    (hd : HessianData z F hg R K γ β) (hu : ContMDiff I ℝ₀ ∞ u) :
    (MemLp (covectorLength g (mvfderiv I u)) 2 (volumeMeasure hg) →
      eLpNorm (second F u) (3/2) (volumeMeasure hg) +
          eLpNorm (Green.LogLapse.P hg u) (3/2) (volumeMeasure hg) ≤
        ENNReal.ofReal (hessianCost K) *
          (eLpNorm (laplacian hg u) (3/2) (volumeMeasure hg) +
            eLpNorm (covectorLength g (mvfderiv I u)) 2 (volumeMeasure hg))) ∧
    (MemLp (covectorLength g (mvfderiv I u)) 2 (volumeMeasure hg) →
      MemLp (laplacian hg u) 2 (volumeMeasure hg) →
      eLpNorm (second F u) 2 (volumeMeasure hg) +
          eLpNorm (Green.LogLapse.P hg u) 2 (volumeMeasure hg) +
            eLpNorm (covectorLength g (mvfderiv I u)) 6 (volumeMeasure hg) ≤
        ENNReal.ofReal (hessianCost K) * eLpNorm (laplacian hg u) 2 (volumeMeasure hg)) ∧
    (MemLp (covectorLength g (mvfderiv I u)) 3 (volumeMeasure hg) →
      MemLp (laplacian hg u) 3 (volumeMeasure hg) →
      eLpNorm (second F u) 3 (volumeMeasure hg) +
          eLpNorm (Green.LogLapse.P hg u) 3 (volumeMeasure hg) ≤
        ENNReal.ofReal (hessianCost K) *
          (eLpNorm (laplacian hg u) 3 (volumeMeasure hg) +
            eLpNorm (covectorLength g (mvfderiv I u)) 3 (volumeMeasure hg))) := by
  haveI : T2Space M := GlobalChart.hausdorff z
  have hK : 0 ≤ K := zero_le_one.trans hd.bound
  have h₁ := firstCost_ge_one hK
  have h₂ := inverseCost_ge_one 2
  have h₃ := secondCost_nonneg K
  have hc := hd.comparable
  have hγ := ht.margin_le
  have hm := hd.flux_le
  have hs (p : ℝ≥0∞) : eLpNorm (second F u) p (volumeMeasure hg) +
      eLpNorm (Green.LogLapse.P hg u) p (volumeMeasure hg) ≤
        ENNReal.ofReal 2 * eLpNorm (total F hg u) p (volumeMeasure hg) := by
    rw [ENNReal.ofReal_ofNat,two_mul]
    exact add_le_add (hessians_le_total F hg hu p).1 (hessians_le_total F hg hu p).2
  refine ⟨fun _ => ?_,fun h₄ h₅ => ?_,fun h₄ h₅ => ?_⟩
  · haveI : ENNReal.HolderTriple 6 2 (3/2) :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
    refine (hs _).trans ((mul_le_mul_right (total_direct z F hg hu hc hγ hm hK (q := 6) (r := 2)
      (Or.inl rfl) (by norm_num) hd.rotation_six) _).trans ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul zero_le_two]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    unfold hessianCost
    nlinarith
  · haveI : ENNReal.HolderTriple 3 6 2 :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
    have h₆ := gradient_six z F hg hu hc hγ hm h₄ h₅
    have h₇ := total_direct z F hg hu hc hγ hm hK (q := 3) (r := 6) (Or.inr rfl) le_rfl
      hd.rotation_three
    refine (add_le_add ((hs _).trans (mul_le_mul_right (h₇.trans (mul_le_mul_right
      (add_le_add_right h₆ _) _)) _)) h₆).trans ?_
    have h₈ : eLpNorm (laplacian hg u) 2 (volumeMeasure hg) + ENNReal.ofReal (inverseCost 2) *
        eLpNorm (laplacian hg u) 2 (volumeMeasure hg) = ENNReal.ofReal (1 + inverseCost 2) *
          eLpNorm (laplacian hg u) 2 (volumeMeasure hg) := by
      rw [ENNReal.ofReal_add zero_le_one (zero_le_one.trans h₂),ENNReal.ofReal_one,add_mul,one_mul]
    rw [h₈,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity),← add_mul,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    unfold hessianCost
    linarith
  · refine (hs _).trans ((mul_le_mul_right (total_three z F hg hu hc hγ hm hK hd.rotation_six
      h₅ h₄) _).trans ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul zero_le_two]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    unfold hessianCost
    nlinarith

end Theorem

/-- **Theorem `st:a25-leaf-inverse:hessians`.** The constant `C` is fixed after `R_*` and `K_ℓ`
and before the admissible family `N` of Euclidean constants, the tolerances, the manifold and its
data. The source is `h = Δ_g u`, or a smooth function that satisfies the weak equation. `second` is
the square sum of the array `(e_i e_j u)`, and `LogLapse.P` is the metric length of `∇²u`. The third
estimate also holds for `d²u`. -/
theorem leaf_hessians {R K : ℝ} (_ : 1 ≤ R) (hK : 1 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (N : ℝ → ℝ) (γ β : ℝ), Tolerances N γ β →
    ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M] [MeasurableSpace M]
      [BorelSpace M] [SecondCountableTopology M] (g : BilinearField I M) (hg : IsRiemannian I g)
      (z : Diffeomorph I I M X ∞) (F : Frame g), HessianData z F hg R K γ β →
    ∀ u h : M → ℝ, ContMDiff I ℝ₀ ∞ u →
      (h = laplacian hg u ∨ (ContMDiff I ℝ₀ ∞ h ∧ ∀ φ : M → ℝ, ContMDiff I ℝ₀ ∞ φ →
        HasCompactSupport φ → ∫ x, pair g (mvfderiv I u) (mvfderiv I φ) x ∂volumeMeasure hg =
          -∫ x, h x * φ x ∂volumeMeasure hg)) →
      (MemLp u 6 (volumeMeasure hg) →
        MemLp (covectorLength g (mvfderiv I u)) 2 (volumeMeasure hg) →
        MemLp h (3/2) (volumeMeasure hg) →
        eLpNorm (second F u) (3/2) (volumeMeasure hg) +
            eLpNorm (Green.LogLapse.P hg u) (3/2) (volumeMeasure hg) ≤
          ENNReal.ofReal C * (eLpNorm h (3/2) (volumeMeasure hg) +
            eLpNorm (covectorLength g (mvfderiv I u)) 2 (volumeMeasure hg))) ∧
      (MemLp u 6 (volumeMeasure hg) →
        MemLp (covectorLength g (mvfderiv I u)) 2 (volumeMeasure hg) →
        MemLp h 2 (volumeMeasure hg) →
        eLpNorm (second F u) 2 (volumeMeasure hg) +
            eLpNorm (Green.LogLapse.P hg u) 2 (volumeMeasure hg) +
              eLpNorm (covectorLength g (mvfderiv I u)) 6 (volumeMeasure hg) ≤
          ENNReal.ofReal C * eLpNorm h 2 (volumeMeasure hg)) ∧
      (MemLp (covectorLength g (mvfderiv I u)) 3 (volumeMeasure hg) →
        MemLp h 3 (volumeMeasure hg) →
        eLpNorm (second F u) 3 (volumeMeasure hg) +
            eLpNorm (Green.LogLapse.P hg u) 3 (volumeMeasure hg) ≤
          ENNReal.ofReal C * (eLpNorm h 3 (volumeMeasure hg) +
            eLpNorm (covectorLength g (mvfderiv I u)) 3 (volumeMeasure hg))) := by
  refine ⟨hessianCost K,hessianCost_ge_one (zero_le_one.trans hK),?_⟩
  intro N γ β ht M _ _ _ _ _ _ g hg z F hd u h hu he
  haveI : T2Space M := GlobalChart.hausdorff z
  have hl : h = laplacian hg u := he.elim id fun hw =>
    funext fun x => ((laplacian_iff hg hu hw.1.continuous).mpr hw.2 x).symm
  subst hl
  obtain ⟨h₁,h₂,h₃⟩ := hessian_estimates z F hg ht hd hu
  exact ⟨fun _ hd _ => h₁ hd,fun _ => h₂,h₃⟩

end Curvature.LeafHessian
