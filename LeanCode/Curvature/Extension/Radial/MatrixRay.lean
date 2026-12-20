import Curvature.Extension.Radial.RayTests
import Curvature.Extension.Radial.LocalIntegral

/-!
# Entrywise ray kernels and test identities

Use a common compact profile for all entries of a matrix. Each integral
can be taken over the product or in either order. The matrix norm is used
only after proving all entrywise integrability statements.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Distributions

noncomputable section

namespace Curvature.Extension.Radial

def matrixRay (m : ℤ) (B : X → Matrix3) (x : X) : Matrix3 :=
  Matrix.of fun i j => ray m (fun z => B z i j) x

def matrixProduct (k : ℕ) (B J : X → Matrix3) (p : ℝ × X) : ℝ :=
  p.1 ^ k * matrixPair (B p.2) (J (p.1 • p.2))

structure CompactProfile (d : Dir) (B : X → Matrix3) : Prop where
  smooth : ∀ i j, ContDiff ℝ ∞ (fun z => B z i j)
  support : ∀ i j, tsupport (fun z => B z i j) ⊆ closedBall (axis d) (1 / 8)

variable {d : Dir} {B J : X → Matrix3} {m : ℤ} {k : ℕ}

theorem matrixRay_entry_integrable (hB : CompactProfile d B) (m : ℤ) (x : X) (i j : Spatial) :
    IntegrableOn (fun t : ℝ => t ^ m * B (t⁻¹ • x) i j) (Ioi 0) := by
  by_cases hx : x = 0
  · have he : B 0 i j = 0 := by
      by_contra h
      have hz := (norm_bounds (mem_closedBall_iff_norm.mp
        (hB.support i j (subset_tsupport _ h)))).1
      norm_num at hz
    simp [hx, he]
  have hpos := norm_pos_iff.mpr hx
  let L := Icc (‖x‖ / 2) (2 * ‖x‖)
  let f (t : ℝ) := t ^ m * B (t⁻¹ • x) i j
  have hc : ContinuousOn f L := by
    have hn (t) (ht : t ∈ L) : t ≠ 0 := (lt_of_lt_of_le (half_pos hpos) ht.1).ne'
    exact (continuousOn_id.zpow₀ m (fun t ht => Or.inl (hn t ht))).mul
      ((hB.smooth i j).continuous.comp_continuousOn ((continuousOn_id.inv₀ hn).smul continuousOn_const))
  have hi : IntegrableOn f L := hc.integrableOn_Icc
  apply (hi.integrable_indicator measurableSet_Icc).integrableOn.congr_fun _ measurableSet_Ioi
  intro t ht
  by_cases hl : t ∈ L
  · exact indicator_of_mem hl f
  rw [indicator_of_notMem hl]
  have ht' : 0 < t := ht
  symm
  have he : B (t⁻¹ • x) i j = 0 := by
    by_contra h
    obtain ⟨hl',hu'⟩ := norm_bounds
      (mem_closedBall_iff_norm.mp (hB.support i j (subset_tsupport _ h)))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht'.le), le_inv_mul_iff₀ ht'] at hl'
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht'.le), inv_mul_le_iff₀ ht'] at hu'
    exact hl ⟨by linarith, by linarith⟩
  simp only [he, mul_zero]

theorem matrixRay_symm (hs : ∀ z, (B z).IsSymm) (m : ℤ) (x : X) :
    (matrixRay m B x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, matrixRay, Matrix.of_apply, ray]
  exact integral_congr_ae (Eventually.of_forall fun _ => congrArg (_ * ·) ((hs _).apply i j))

theorem matrixRay_trace (hB : CompactProfile d B) (ht : ∀ z, (B z).trace = 0) (m : ℤ) (x : X) :
    (matrixRay m B x).trace = 0 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, matrixRay, Matrix.of_apply, ray]
  rw [← integral_finsetSum _ (fun i _ => matrixRay_entry_integrable hB m x i i)]
  have he (z) : ∑ i, B z i i = 0 := ht z
  simp only [← Finset.mul_sum, he, mul_zero, integral_zero]

private theorem matrixProduct_sum (k : ℕ) (B J : X → Matrix3) :
    matrixProduct k B J = fun p => ∑ i, ∑ j,
      rayProduct k (fun z => B z i j) (fun x => J x i j) p := by
  funext p
  simp only [matrixProduct, matrixPair, Finset.mul_sum, rayProduct, mul_assoc]

theorem matrixProduct_integrable (hB : CompactProfile d B)
    (hJ : ∀ i j, Continuous (fun x => J x i j))
    (hk : ∀ i j, HasCompactSupport (fun x => J x i j)) (k : ℕ) :
    Integrable (matrixProduct k B J) (positiveLine.prod volume) := by
  rw [matrixProduct_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    rayProduct_integrable k (hB.support i j) (hB.smooth i j).continuous (hJ i j) (hk i j)

theorem matrixRay_pairing (hB : CompactProfile d B)
    (hJ : ∀ i j, Continuous (fun x => J x i j))
    (hk : ∀ i j, HasCompactSupport (fun x => J x i j)) (hm : m + 3 = k) :
    Integrable (fun x => matrixPair (matrixRay m B x) (J x)) ∧
    (∫ x, matrixPair (matrixRay m B x) (J x)) =
      ∫ p, matrixProduct k B J p ∂positiveLine.prod volume := by
  let P (i j : Spatial) := rayProduct k (fun z => B z i j) (fun x => J x i j)
  let Q (i j : Spatial) (x : X) := ray m (fun z => B z i j) x * J x i j
  have hi (i j) : Integrable (P i j) (positiveLine.prod volume) :=
    rayProduct_integrable k (hB.support i j) (hB.smooth i j).continuous (hJ i j) (hk i j)
  have he (i j) : Integrable (Q i j) ∧ (∫ x, Q i j x) = ∫ p, P i j p ∂positiveLine.prod volume :=
    let H := ray_pairing hm (hB.support i j) (hB.smooth i j).continuous (hJ i j) (hk i j)
    ⟨H.1, H.2.trans (integral_prod _ (hi i j)).symm⟩
  have hq (i) := integrable_finsetSum Finset.univ (fun j _ => (he i j).1)
  have hp (i) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  refine ⟨integrable_finsetSum _ (fun i _ => hq i), ?_⟩
  rw [matrixProduct_sum]
  change (∫ x, ∑ i, ∑ j, Q i j x) = ∫ p, ∑ i, ∑ j, P i j p ∂positiveLine.prod volume
  rw [integral_finsetSum _ (fun i _ => hq i), integral_finsetSum _ (fun i _ => hp i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (he i j).1), integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => (he i j).2

end Curvature.Extension.Radial
