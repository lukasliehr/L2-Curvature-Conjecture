import Curvature.Elliptic.DifferenceQuotient.Limit
import Curvature.Measure.TestConvolution
import Curvature.Measure.Mollifier.Local
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Testing the flux equation against translated mollifiers

Part 3, Lemma 11.30, Step 1. The input fields are restricted to a compact
neighbourhood and extended by zero before convolution. At a point whose
closed kernel ball lies inside the domain, derivatives commute with the
gradient and the divergence equations, with no error from the truncation.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient

open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K A : Set (Domain d)} {x : Domain d}
    {u f : Domain d → ℝ} {G F : Domain d → Domain d}
    {ε : ℝ} (ρ : Mollifier (Domain d)) (hε : 0 < ε)

def WeakDivergence (Ω : Opens (Domain d)) (F : Domain d → Domain d) (f : Domain d → ℝ) : Prop :=
  ∀ ψ : 𝓓(Ω, ℝ), (∫ y in (Ω : Set (Domain d)), ⟪F y,gradient ψ y⟫) =
    -∫ y in (Ω : Set (Domain d)), f y * ψ y

theorem divergence_convolution (hF : LocallyIntegrable F) (x : Domain d) :
    divergence (ρ.convolve hε F) x =
      ∫ y, ⟪F y,gradient (ρ.dilate hε).density (x-y)⟫ := by
  let k := (ρ.dilate hε).density
  have hc : ContDiff ℝ ∞ k := (ρ.dilate hε).smooth
  have hk : HasCompactSupport k := (ρ.dilate hε).compact
  have hi (i : Fin d) : Integrable (fun y ↦ coord i k (x-y) • F y) :=
        hF.integrable_smul_left_of_hasCompactSupport
          ((coord_smooth hc i).continuous.comp (Homeomorph.subLeft x).continuous)
          ((compact_directional hc hk [axis i]).comp_homeomorph (Homeomorph.subLeft x))
  have hs (i : Fin d) : Integrable (fun y ↦ F y i * coord i k (x-y)) := by
    let L : Domain d →L[ℝ] ℝ := EuclideanSpace.proj i
    refine (L.integrable_comp (hi i)).congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  simp only [PiLp.inner_apply, Real.inner_apply, divergence]
  change _ = ∫ y, ∑ i, F y i * coord i k (x-y)
  rw [integral_finsetSum _ (fun i _ ↦ hs i)]
  apply Finset.sum_congr rfl
  intro i _
  let L : Domain d →L[ℝ] ℝ := EuclideanSpace.proj i
  have he := L.integral_comp_comm (hi i)
  change L (fderiv ℝ (fun z ↦ ∫ y, k (z-y) • F y) x (axis i)) = _
  rw [derivative_kernel k hk hc hF]
  refine Eq.trans he.symm (integral_congr_ae (.of_forall fun y ↦ ?_))
  dsimp only
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

theorem mollified_divergence (ha : LocallyIntegrable (A.indicator F))
    (h : WeakDivergence Ω F f) (hx : closedBall x (ε * ρ.radius) ⊆ A) (hs : A ⊆ Ω) :
    divergence (ρ.convolve hε (A.indicator F)) x = ρ.convolve hε (A.indicator f) x := by
  let ψ := ρ.kernelTest hε (hx.trans hs)
  let k := (ρ.dilate hε).density
  have hk : tsupport ψ ⊆ A := (ρ.kernel_support hε x).trans hx
  have hd (y) : gradient ψ y = -gradient k (x-y) := by
    apply PiLp.ext
    intro i
    have hh := congrFun (directional_affine (ρ.dilate hε).smooth [axis i] x (-1)) y
    simpa only [neg_one_smul, ← sub_eq_add_neg, List.length_singleton, pow_one, neg_one_mul]
      using! hh
  have hz (y) (hy : y ∉ A) : gradient ψ y = 0 := by
    have hu : fderiv ℝ ψ y = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh ↦ hy (hk (tsupport_fderiv_subset ℝ hh)))
    apply PiLp.ext
    intro i
    change fderiv ℝ ψ y (axis i) = 0
    rw [hu]
    rfl
  have hl : (∫ y, ⟪A.indicator F y, gradient k (x-y)⟫) =
      -(∫ y in (Ω : Set (Domain d)), ⟪F y, gradient ψ y⟫) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy ↦ by rw [hz y (fun hm ↦ hy (hs hm)), inner_zero_right]), ← integral_neg]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, hd, inner_neg_right, neg_neg]
    · rw [indicator_of_notMem hy, inner_zero_left, hz y hy, inner_zero_right, neg_zero]
  rw [divergence_convolution ρ hε ha, hl, h ψ, neg_neg]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy ↦ by
      have hh : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (ψ.tsupport_subset hm))
      rw [hh, mul_zero])]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  change f y * ψ y = ψ y * A.indicator f y
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy, mul_comm]
  · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hk hm)),
      mul_zero, zero_mul]

theorem mollified_gradient (hu : HasWeakGradient Ω u G) (hg : LocallyIntegrable (A.indicator G))
    (hx : closedBall x (ε * ρ.radius) ⊆ interior A) (hs : A ⊆ Ω) :
    gradient (ρ.convolve hε (A.indicator u)) x = ρ.convolve hε (A.indicator G) x := by
  let W : Opens (Domain d) := ⟨interior A, isOpen_interior⟩
  have hu' (i : Fin d) : HasWeakDeriv volume W [axis i] (A.indicator u)
      (fun y ↦ (A.indicator G y) i) := by
    refine ((hu.2 i).restrict (show W ≤ Ω from interior_subset.trans hs)).congr ?_ ?_
    · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with y hy
      exact (indicator_of_mem (interior_subset hy) u).symm
    · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with y hy
      rw [indicator_of_mem (show y ∈ A from interior_subset hy)]
  apply PiLp.ext
  intro i
  let L : Domain d →L[ℝ] ℝ := EuclideanSpace.proj i
  have he := L.integral_comp_comm (ρ.integrable_convolution hε hg x)
  simp_rw [map_smul] at he
  exact (ρ.weak_derivative hε hx (hu' i)).trans he

end Curvature.Elliptic.DifferenceQuotient
