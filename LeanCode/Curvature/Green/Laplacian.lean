import Curvature.Green.Laplacian.Hessian
import Curvature.Green.Laplacian.Localization
import Curvature.Green.Weak.Basic

/-!
# Scalar Laplacian and integration by parts on an open subset

For `st:green:conventions` (4), the Laplacian of a C² function is the
metric trace of the intrinsic Hessian. The divergence formula uses the
positive Riemannian volume density in every smooth chart. Both integrands
against a compactly supported C¹ test are absolutely integrable.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Green

open Atlas Chart
open Harmonic (X laplacian)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {χ : OpenPartialHomeomorph M X} {p : M} {f : M → ℝ} {U : Set M}
    {g : BilinearField I M} [Fintype ι] [DecidableEq ι]

open MeasureTheory
open Harmonic (metricMatrix volumeMeasure)

/-- The contraction of the actual Hessian gives the divergence-form
operator even when the pointwise chart is larger than the scalar domain. -/
theorem hessian_density (hg : IsRiemannian I g) (b : Basis ι ℝ X)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (ho : IsOpen U) (hf : ContMDiffOn I R 2 f U) (hu : p ∈ U) :
    (∑ i, ∑ j, (gram (coefficients χ g (χ p)) b)⁻¹ i j *
      Tensor.inChart b χ (Tensor.hessian b hg.toSmoothMetric f) Fin.elim0 ![i,j] (χ p)) =
      (Real.sqrt (metricMatrix χ g (χ p)).det)⁻¹ *
        ∑ i : Fin 3, fderiv ℝ (fun y => Real.sqrt (metricMatrix χ g y).det *
          ∑ j : Fin 3, (metricMatrix χ g y)⁻¹ i j *
            fderiv ℝ (f ∘ χ.symm) y (Sobolev.axis j)) (χ p) (Sobolev.axis i) :=
  (trace_hessian hg b hχ hp ho hf hu).symm.trans (Harmonic.laplacian_formula hg hχ hp ho hf hu)

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem laplacian_parts (hg : IsRiemannian I g) (ho : IsOpen U)
    (hf : ContMDiffOn I R 2 f U) {ψ : M → ℝ} (hψ : Test U 1 ψ) :
    IntegrableOn (fun p => ψ p * laplacian hg f p) U (volumeMeasure hg) ∧
    IntegrableOn (pair g (mvfderiv I f) (mvfderiv I ψ)) U (volumeMeasure hg) ∧
    (∫ p in U, ψ p * laplacian hg f p ∂volumeMeasure hg) =
      -(∫ p in U, pair g (mvfderiv I f) (mvfderiv I ψ) p ∂volumeMeasure hg) := by
  obtain ⟨hφ,hK,hs⟩ := hψ.indicator ho
  let φ := U.indicator ψ
  let K := tsupport φ
  have hc : IsCompact K := hK
  obtain ⟨F,hF,_,_,he⟩ := localize₂ ho hf hc hs
  have hv : ContMDiff I (I).tangent 1 (T% (gradient I g F)) :=
    contMDiffOn_univ.mp (Harmonic.gradient_regular hg.toSmoothMetric isOpen_univ hF.contMDiffOn)
  have hk : IsCompact (K ∩ vectorSupport (gradient I g F)) :=
    hc.of_isClosed_subset ((isClosed_tsupport _).inter isClosed_closure) inter_subset_left
  obtain ⟨hi,hj,hparts⟩ := hg.global_parts (EuclideanSpace.basisFun (Fin 3) ℝ) hv hφ hk
  let A := fun p => ψ p * laplacian hg f p
  let B := pair g (mvfderiv I f) (mvfderiv I ψ)
  have h₁ : (fun p => φ p * hg.divergence (gradient I g F) p) = U.indicator A := by
    funext p
    by_cases hp : p ∈ U
    · rw [indicator_of_mem hp,show φ p = ψ p from indicator_of_mem hp ψ]
      by_cases h : p ∈ K
      · exact congrArg (ψ p * ·) (laplacian_germ hg ho hf hp hF (he p h))
      · have hz : ψ p = 0 := (indicator_of_mem hp ψ).symm.trans
          (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds
        simp [A,hz]
    · simp [φ,hp]
  have h₂ : (fun p => mvfderiv I φ p (gradient I g F p)) = U.indicator B := by
    funext p
    by_cases h : p ∈ K
    · have hp := hs h
      have hφ' : mvfderiv I φ p = mvfderiv I ψ p :=
        (indicator_germ (ψ := ψ) ho hp).mfderiv_eq
      have hF' : mvfderiv I F p = mvfderiv I f p := (he p h).mfderiv_eq
      rw [indicator_of_mem hp,hφ',gradient,hF']
      exact pair_symm hg _ _ _
    · have hz : mvfderiv I φ p = 0 :=
        ((notMem_tsupport_iff_eventuallyEq.mp h).mfderiv_eq («I» := I) (I' := R)).trans
          (mvfderiv_const («I» := I) (0 : ℝ))
      rw [hz,zero_apply]
      by_cases hp : p ∈ U
      · have hφ' : mvfderiv I φ p = mvfderiv I ψ p :=
          (indicator_germ (ψ := ψ) ho hp).mfderiv_eq
        rw [indicator_of_mem hp]
        change 0 = mvfderiv I f p ((g p).inverse (mvfderiv I ψ p))
        rw [← hφ',hz,map_zero,map_zero]
      · exact (indicator_of_notMem hp B).symm
  rw [h₁] at hi hparts
  rw [h₂] at hj hparts
  rw [integral_indicator ho.measurableSet,integral_indicator ho.measurableSet] at hparts
  exact ⟨(integrable_indicator_iff ho.measurableSet).mp hi,
    (integrable_indicator_iff ho.measurableSet).mp hj,hparts⟩

end Curvature.Green
