import Curvature.Extension.Radial.VectorTest
import Curvature.Extension.Radial.WeakAdjoint
import Curvature.Extension.Radial.LocalIntegral
import Mathlib.MeasureTheory.Group.Prod

/-!
# Adjoint tests on matrix convolutions

Part 5, Theorem 25.6 (`sc:ce-radial:momentum-right-inverse`). Absolute
integrability is required only with the first variable in a compact
set. The proof tests arbitrary a.e. representatives of individual entries.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace

namespace Curvature.Extension.Radial

theorem compact_kernel_integrable {k f : X → ℝ} (hk : LocallyIntegrable k)
    (hf : Integrable f) (hK : HasCompactSupport f) (A : Set X) (hA : IsCompact A) :
    IntegrableOn (fun p : X × X ↦ k (p.1-p.2) * f p.2)
      (A ×ˢ univ) (volume.prod volume) := by
  let S := (fun p : X × X ↦ p.1-p.2) '' (A ×ˢ tsupport f)
  have hc : IsCompact S := (hA.prod (show IsCompact (tsupport f) from hK)).image
    (continuous_fst.sub continuous_snd)
  have hi := (hk.integrableOn_isCompact hc).integrable_indicator hc.measurableSet
  have hm := (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable
    (hi.mul_prod hf)
  apply (hm.integrableOn (s := A ×ˢ univ)).congr_fun _ (hA.measurableSet.prod MeasurableSet.univ)
  rintro ⟨x,y⟩ hxy
  change S.indicator k (x-y) * f y = k (x-y) * f y
  by_cases hy : y ∈ tsupport f
  · rw [indicator_of_mem (show x-y ∈ S from ⟨(x,y), ⟨hxy.1, hy⟩, rfl⟩)]
  · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]

private theorem matrix_test_entry {B : X × X → ℝ} {φ : X → ℝ}
    (hi : ∀ A : Set X, IsCompact A → IntegrableOn B (A ×ˢ univ) (volume.prod volume))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p ↦ B p * φ p.1) (volume.prod volume) := by
  let S := tsupport φ ×ˢ (univ : Set X)
  have hs : Function.support (fun p ↦ B p * φ p.1) ⊆ S := by
    intro p hp
    exact ⟨subset_tsupport _ (fun h ↦ hp (by simp [h])), mem_univ _⟩
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  have hB : Integrable B ((volume.prod volume).restrict S) := hi _ hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ
  simp_rw [mul_comm (B _)]
  exact hB.bdd_mul (hφ.comp continuous_fst).aestronglyMeasurable (.of_forall fun p ↦ hC p.1)

/-- Integrate each entry first against the source, then exchange the two
integrals after multiplying by the fixed compact test. -/
theorem matrix_test_fubini {B : X × X → Matrix3} {V φ : X → Matrix3}
    (hi : ∀ i j, ∀ A : Set X, IsCompact A →
      IntegrableOn (fun p ↦ B p i j) (A ×ˢ univ) (volume.prod volume))
    (hV : ∀ i j, (fun x ↦ V x i j) =ᵐ[volume] fun x ↦ ∫ y, B (x,y) i j)
    (hφ : ∀ i j, Continuous (fun x ↦ φ x i j))
    (hc : ∀ i j, HasCompactSupport (fun x ↦ φ x i j)) :
    IntegralMatch (fun x ↦ matrixPair (V x) (φ x))
      (fun y ↦ ∫ x, matrixPair (B (x,y)) (φ x)) := by
  let H := fun i j (p : X × X) ↦ B p i j * φ p.1 i j
  let J := fun p : X × X ↦ matrixPair (B p) (φ p.1)
  have hH (i j) : Integrable (H i j) (volume.prod volume) :=
    matrix_test_entry (hi i j) (hφ i j) (hc i j)
  have hJ : Integrable J (volume.prod volume) :=
    integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hH i j))
  have hi' : ∀ᵐ x ∂volume, ∀ i j, Integrable (fun y ↦ H i j (x,y)) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hH i j).prod_right_ae
  have he : ∀ᵐ x ∂volume, ∀ i j, V x i j = ∫ y, B (x,y) i j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hV i j
  have hleft : (fun x ↦ matrixPair (V x) (φ x)) =ᵐ[volume] fun x ↦ ∫ y, J (x,y) := by
    filter_upwards [hi', he] with x hx hx'
    change ∑ i, ∑ j, V x i j * φ x i j = ∫ y, ∑ i, ∑ j, H i j (x,y)
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hx i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ ↦ hx i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [hx' i j, ← integral_mul_const]
  exact ⟨hJ.integral_prod_left.congr hleft.symm, hJ.integral_prod_right,
    (integral_congr_ae hleft).trans ((integral_prod J hJ).symm.trans (integral_prod_symm J hJ))⟩

theorem LStar_translate (φ : X → ℝ) (x y : X) :
    LStar (fun z ↦ φ (z+y)) x = LStar φ (x+y) := by
  have he (i j : Spatial) :
      partial₂ i j (fun z ↦ φ (z+y)) x = partial₂ i j φ (x+y) := by
    have hh : partial₁ j (fun z ↦ φ (z+y)) = fun z ↦ partial₁ j φ (z+y) :=
      funext fun _ ↦ by simp only [partial₁, fderiv_comp_add_right]
    rw [partial₂, partial₂, hh, partial₁, fderiv_comp_add_right, partial₁]
  simp only [LStar, laplace, he]

theorem DStar_translate (φ : X → X) (x y : X) :
    DStar (fun z ↦ φ (z+y)) x = DStar φ (x+y) := by
  have he : jac (fun z ↦ φ (z+y)) x = jac φ (x+y) := by
    ext i j
    exact congrArg (fun T : X →L[ℝ] ℝ ↦ T (basisVector i))
      (fderiv_comp_add_right (x := x) (f := fun z ↦ φ z j) y)
  rw [DStar, strain, he]
  rfl

theorem K₂_test (d : Dir) (f : X → ℝ) (hi : ∀ i j, ∀ A : Set X, IsCompact A →
    IntegrableOn (fun p : X × X ↦ K₂ d (p.1-p.2) (f p.2) i j) (A ×ˢ univ)
      (volume.prod volume)) {V : X → Matrix3}
    (hV : ∀ i j, (fun x ↦ V x i j) =ᵐ[volume] fun x ↦ ∫ y, K₂ d (x-y) (f y) i j)
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    IntegralMatch (fun x ↦ matrixPair (V x) (LStar φ x)) (fun y ↦ φ y * f y) := by
  have h := matrix_test_fubini (B := fun p ↦ K₂ d (p.1-p.2) (f p.2)) (φ := LStar φ) hi hV
    (fun i j ↦ (LStar_smooth hφ i j).continuous) (LStar_compact hc)
  have he (y : X) : (∫ x, matrixPair (K₂ d (x-y) (f y)) (LStar φ x)) = φ y * f y := by
    have hs : ContDiff ℝ ∞ (fun z ↦ φ (z+y)) := hφ.comp (contDiff_id.add contDiff_const)
    have ht := (K₂_pairing d hs (hc.comp_homeomorph (Homeomorph.addRight y))).2
    simp_rw [LStar_translate, zero_add] at ht
    have hp (x : X) : matrixPair (K₂ d x (f y)) (LStar φ (x+y)) =
        f y * matrixPair (K₂ d x 1) (LStar φ (x+y)) := by
      simp only [matrixPair, K₂_apply, Matrix.smul_apply, smul_eq_mul, one_mul, Finset.mul_sum,
        mul_assoc]
    rw [← integral_add_right_eq_self (fun x ↦ matrixPair (K₂ d (x-y) (f y)) (LStar φ x)) y]
    simp_rw [add_sub_cancel_right, hp, integral_const_mul, ht, mul_comm (f y)]
  simpa only [he] using h

theorem K₁_test (d : Dir) (f : X → X) (hi : ∀ i j, ∀ A : Set X, IsCompact A →
    IntegrableOn (fun p : X × X ↦ K₁ d (p.1-p.2) (f p.2) i j) (A ×ˢ univ)
      (volume.prod volume)) {U : X → Matrix3}
    (hU : ∀ i j, (fun x ↦ U x i j) =ᵐ[volume] fun x ↦ ∫ y, K₁ d (x-y) (f y) i j)
    {φ : X → X} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    IntegralMatch (fun x ↦ matrixPair (U x) (DStar φ x)) (fun y ↦ ⟪φ y, f y⟫) := by
  have h := matrix_test_fubini (B := fun p ↦ K₁ d (p.1-p.2) (f p.2)) (φ := DStar φ) hi hU
    (fun i j ↦ (DStar_smooth hφ i j).continuous) (DStar_compact hc)
  have he (y : X) : (∫ x, matrixPair (K₁ d (x-y) (f y)) (DStar φ x)) = ⟪φ y, f y⟫ := by
    have hs : ContDiff ℝ ∞ (fun z ↦ φ (z+y)) := hφ.comp (contDiff_id.add contDiff_const)
    have ht := (K₁_pairing d (f y) hs (hc.comp_homeomorph (Homeomorph.addRight y))).2
    simp_rw [DStar_translate, zero_add] at ht
    rw [real_inner_comm] at ht
    rw [← integral_add_right_eq_self (fun x ↦ matrixPair (K₁ d (x-y) (f y)) (DStar φ x)) y]
    simpa only [add_sub_cancel_right] using ht
  simpa only [he] using h

end Curvature.Extension.Radial
