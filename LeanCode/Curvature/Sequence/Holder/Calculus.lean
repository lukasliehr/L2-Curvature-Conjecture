import Curvature.Geometry.Atlas
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Calculus and compactness for sequence estimates

Items (B3), (B13) and (B14) of `st:sequence:background`. All ordinary
derivatives are at interior points, and the chart formulas act on the
given manifold tangent vector via the chart differential.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Real RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Sequence.Background

variable {ι : Type*}

theorem finite_cauchy (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i)^2 ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, b i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem inner_cauchy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E) :
    |⟪v,w⟫| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem product_rule [DecidableEq ι] {s : Finset ι} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    HasFDerivAt (fun y => ∏ i ∈ s, f i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • fderiv ℝ (f i) x) x :=
  HasFDerivAt.finsetProd fun i hi => (hf i hi).hasFDerivAt

theorem chain_rule {f : E → ℝ} {φ : ℝ → ℝ} (hf : DifferentiableAt ℝ f x)
    (hφ : DifferentiableAt ℝ φ (f x)) :
    HasFDerivAt (φ ∘ f) (deriv φ (f x) • fderiv ℝ f x) x :=
  hφ.hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt

/-- This records the actual open neighbourhood on which the composite
uses only the given restrictions. -/
theorem composition_domain {f : E → ℝ} {U : Set E} {W : Set ℝ} (ho : IsOpen U) (hx : x ∈ U)
    (hw : IsOpen W) (hfx : f x ∈ W) (hf : DifferentiableAt ℝ f x) :
    U ∩ f ⁻¹' W ∈ 𝓝 x :=
  inter_mem (ho.mem_nhds hx) (hf.continuousAt.preimage_mem_nhds (hw.mem_nhds hfx))

theorem line_derivative {f : E → ℝ} (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f x v) 0 ∧
    Tendsto (fun s : ℝ => (f (x + s • v) - f x) / s) (𝓝[≠] 0) (𝓝 (fderiv ℝ f x v)) := by
  have hd := hf.hasFDerivAt.hasLineDerivAt v
  exact ⟨hd,by simpa only [smul_eq_mul,div_eq_inv_mul] using hd.tendsto_slope_zero⟩

theorem limit_order {l : Filter ι} [l.NeBot] {f g : ι → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hle : f ≤ᶠ[l] g) : a ≤ b :=
  le_of_tendsto_of_tendsto hf hg hle

theorem sqrt_derivative {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt Real.sqrt (1 / (2 * √s)) s ∧ (s < 0 → √s = 0 ∧ 1 / (2 * √s) = 0) :=
  ⟨Real.hasDerivAt_sqrt hs,fun h => by simp [Real.sqrt_eq_zero_of_nonpos h.le]⟩

theorem trigonometry :
    Function.Periodic Real.sin (2*π) ∧ Function.Periodic Real.cos (2*π) ∧
    ∀ x : ℝ, HasDerivAt Real.sin (Real.cos x) x ∧ HasDerivAt Real.cos (-Real.sin x) x ∧
      Real.sin x ^ 2 + Real.cos x ^ 2 = 1 :=
  ⟨Real.sin_periodic,Real.cos_periodic,
    fun x => ⟨Real.hasDerivAt_sin x,Real.hasDerivAt_cos x,Real.sin_sq_add_cos_sq x⟩⟩

section Chart
local notation "I" => 𝓘(ℝ, E)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {χ : OpenPartialHomeomorph M E} {p : M}

theorem chart_derivative (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    {f : E → ℝ} (hf : DifferentiableAt ℝ f (χ p)) (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ) (f ∘ χ) p v = fderiv ℝ f (χ p) (Atlas.differential hχ hp v) := by
  rw [mfderiv_comp _ (mdifferentiableAt_iff_differentiableAt.mpr hf)
    ((contMDiffAt_of_mem_maximalAtlas hχ hp).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  rfl

theorem chart_product [DecidableEq ι] {s : Finset ι} {f : ι → E → ℝ}
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) (χ p)) (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ) (fun q => ∏ i ∈ s, f i (χ q)) p v =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j (χ p)) * (show ℝ from mfderiv I 𝓘(ℝ) (f i ∘ χ) p v) := by
  have hd := product_rule hf
  refine (chart_derivative hχ hp hd.differentiableAt v).trans ?_
  rw [hd.fderiv,sum_apply]
  exact Finset.sum_congr rfl fun i hi => by
    rw [chart_derivative hχ hp (hf i hi) v,smul_apply,smul_eq_mul]

theorem chart_chain {f : E → ℝ} {φ : ℝ → ℝ} (hχ : χ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (hf : DifferentiableAt ℝ f (χ p))
    (hφ : DifferentiableAt ℝ φ (f (χ p))) (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ) (φ ∘ f ∘ χ) p v = deriv φ (f (χ p)) * (show ℝ from mfderiv I 𝓘(ℝ) (f ∘ χ) p v) := by
  have hd := chain_rule hf hφ
  refine (chart_derivative hχ hp hd.differentiableAt v).trans ?_
  rw [hd.fderiv,chart_derivative hχ hp hf v,smul_apply,smul_eq_mul]

end Chart

theorem compact_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} {K : Set A} (hf : Continuous f) (hK : IsCompact K) : IsCompact (f '' K) :=
  hK.image hf

theorem compact_maximum {A : Type*} [TopologicalSpace A] {f : A → ℝ} {K : Set A}
    (hf : Continuous f) (hK : IsCompact K) (hn : K.Nonempty) :
    ∃ x ∈ K, IsMaxOn f K x :=
  hK.exists_isMaxOn hn hf.continuousOn

theorem compact_of_closed_bounded [FiniteDimensional ℝ E] {K : Set E} (hc : IsClosed K)
    (hb : Bornology.IsBounded K) : IsCompact K := by
  letI := FiniteDimensional.proper ℝ E
  exact isCompact_of_isClosed_isBounded hc hb

end Curvature.Sequence.Background
