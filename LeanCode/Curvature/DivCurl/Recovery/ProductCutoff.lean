import Curvature.DivCurl.Recovery.FiniteCutoff

/-!
# Cutoffs in the restriction of the ambient jets

For `st:a21-intrinsic-recovery:bounds`, an old-slot correction costs
one factor of the second form. Put the cutoff entirely on the other
factor. Only the unweighted fourth norm of the second form is used.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.DivCurl.Recovery

variable {A J : Type*} [MeasurableSpace A] [Fintype J] {μ : Measure A}

def productCost (n : ℕ) (D V K : ℝ) : ℝ :=
  (n * D)^2 * (2 * (V^2 + K^2))

private theorem product_sq {n : ℕ} {D V K X u : ℝ} (hx : 0 ≤ X)
    (h : X ≤ n * (D * (V + K * u))) :
    X^2 ≤ productCost n D V K * (1 + u^2 + X) := by
  refine (pow_le_pow_left₀ hx h 2).trans ?_
  rw [← mul_assoc, mul_pow, productCost, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [sq_nonneg (V - K * u),sq_nonneg (V * u),sq_nonneg K,
    mul_nonneg (sq_nonneg V) hx,mul_nonneg (sq_nonneg K) hx]

theorem cutoff_product {χ z w k : A → ℝ} {G : J → A → ℝ} {D V K : ℝ}
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hχ : ∀ x, χ x ∈ Icc (0:ℝ) 1) (hw₀ : ∀ x, 0 ≤ w x)
    (hw : Measurable w) (hk : Measurable k) (hm : Measurable (χ * z))
    (hv : eLpNorm w 2 μ ≤ ENNReal.ofReal V) (hk₄ : eLpNorm k 4 μ ≤ ENNReal.ofReal K)
    (hz : eLpNorm (χ * z) 4 μ < ⊤)
    (hg : ∀ i x, 0 ≤ G i x)
    (hd : ∀ x, ∑ i, G i x ≤ D * (w x + k x * z x)) :
    cutoffSum μ χ G ^ 2 ≤ productCost (Fintype.card J) D V K *
      (1 + (eLpNorm (χ * z) 4 μ).toReal ^ 2 + cutoffSum μ χ G) := by
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  let u := (eLpNorm (χ * z) 4 μ).toReal
  have hu : 0 ≤ u := ENNReal.toReal_nonneg
  have hp : eLpNorm (k * (χ * z)) 2 μ ≤ ENNReal.ofReal K * ENNReal.ofReal u := by
    rw [show ENNReal.ofReal u = eLpNorm (χ * z) 4 μ from ENNReal.ofReal_toReal hz.ne]
    exact (eLpNorm_smul_le_mul_eLpNorm (μ := μ) (p := 4) (q := 4) (r := 2)
      hm.aestronglyMeasurable hk.aestronglyMeasurable).trans (mul_le_mul_left hk₄ _)
  have he (i : J) : eLpNorm (χ * G i) 2 μ ≤ ENNReal.ofReal (D * (V + K * u)) := by
    have le : eLpNorm (χ * G i) 2 μ ≤ eLpNorm (D • (w + k * (χ * z))) 2 μ := by
      apply eLpNorm_mono
      intro x
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (hχ x).1 (hg i x))]
      refine le_trans ?_ (le_abs_self _)
      have hi := (Finset.single_le_sum (f := fun j => G j x)
        (fun j _ => hg j x) (Finset.mem_univ i)).trans (hd x)
      refine (mul_le_mul_of_nonneg_left hi (hχ x).1).trans ?_
      calc
        _ = D * (χ x * w x + k x * (χ x * z x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_of_le_one_left (hw₀ x) (hχ x).2) le_rfl) hD
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg hD] at le
    rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_add hV (by positivity), ENNReal.ofReal_mul hK]
    exact le.trans (mul_le_mul_right ((eLpNorm_add_le hw.aestronglyMeasurable
      (hk.mul hm).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add hv hp)) _)
  apply product_sq (cutoffSum_nonneg _ _ _)
  simpa only [cutoffSum,u,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using!
    Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ D * (V + K * u)) (he i)

end Curvature.DivCurl.Recovery
