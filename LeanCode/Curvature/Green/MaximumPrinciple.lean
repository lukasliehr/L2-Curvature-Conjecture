import Curvature.Green.Conventions.Volume
import Curvature.Green.Laplacian
import Curvature.Hilbert.Truncation.PositivePart

/-!
# Maximum principle for compact upper levels

Lemma 136.6, `st:fm207-1:maximum-principle`. The weak inequality is
needed only for tests whose closed support is contained in the strict
positive set. Properness of each compact set supplies a zero of the
truncated test even when the manifold itself is compact.
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure laplacian)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {f z : M → ℝ}

namespace MaximumPrinciple

/-- Apply the Euclidean mean value theorem in each chart. Its target
need not be connected. -/
theorem locallyConstant (hz : ContMDiff I R ∞ z) (hd : ∀ x, mvfderiv I z x = 0) :
    IsLocallyConstant z := by
  intro s
  apply (ChartedSpace.isOpen_iff X _).mpr
  intro x
  let χ := chartAt X x
  have hχ : χ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
  have hc : ContDiffOn ℝ ∞ (z ∘ χ.symm) χ.target :=
    contMDiffOn_iff_contDiffOn.mp (hz.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχ))
  rw [OpenPartialHomeomorph.image_source_inter_eq',← Set.preimage_comp]
  apply χ.open_target.isOpen_inter_preimage_of_fderiv_eq_zero (hc.differentiableOn (by simp))
  intro y hy
  have he := mfderiv_comp y (hz.mdifferentiable (by simp) (χ.symm y))
    ((contMDiffAt_symm_of_mem_maximalAtlas hχ hy).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  apply ContinuousLinearMap.ext
  intro v
  rw [he]
  change mvfderiv I z (χ.symm y) _ = 0
  rw [hd]
  rfl

omit [IsManifold I ∞ M] in
private theorem chain (hf : ContMDiff I R ∞ f) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : M) :
    mvfderiv I (ψ ∘ f) x = deriv ψ (f x) • mvfderiv I f x := by
  have hc := mfderiv_comp x (hψ.contMDiff.mdifferentiable (by simp) (f x))
    (hf.mdifferentiable (by simp) x)
  rw [mfderiv_eq_fderiv] at hc
  apply ContinuousLinearMap.ext
  intro v
  refine (DFunLike.congr_fun hc v).trans ?_
  change fderiv ℝ ψ (f x) (mvfderiv I f x v) = deriv ψ (f x) * mvfderiv I f x v
  exact fderiv_eq_deriv_mul

include hg in
private theorem energy_continuous (hz : ContMDiff I R ∞ z) :
    Continuous (pair g (mvfderiv I z) (mvfderiv I z)) := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  apply ((Hilbert.Sections.gradient_norm_continuous hg hz).pow 2).congr
  intro x
  change ‖gradient I g z x‖ ^ 2 = _
  rw [hg.tangent_norm,← covectorLength_sq hg,covectorLength_eq hg]
  rfl

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Integrability and the sign convention for compact tests. -/
theorem parts (hf : ContMDiff I R ∞ f) (hz : Test univ ∞ z) :
    Integrable (pair g (mvfderiv I f) (mvfderiv I z)) (volumeMeasure hg) ∧
    (∫ x, z x * laplacian hg f x ∂volumeMeasure hg) =
      -(∫ x, pair g (mvfderiv I f) (mvfderiv I z) x ∂volumeMeasure hg) := by
  have h₂ : ContMDiffOn I R 2 f univ :=
    hf.contMDiffOn.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have h₁ : Test univ 1 z := ⟨hz.1.of_le (by simp),hz.2⟩
  simpa only [integrableOn_univ,setIntegral_univ] using
    (laplacian_parts hg isOpen_univ h₂ h₁).2

/-- A nonzero differential would make the continuous energy density
strictly positive on a nonempty open set. -/
theorem differential_zero (hz : Test univ ∞ z)
    (he : (∫ x, pair g (mvfderiv I z) (mvfderiv I z) x ∂volumeMeasure hg) ≤ 0)
    (x : M) : mvfderiv I z x = 0 := by
  letI : (volumeMeasure hg).IsOpenPosMeasure :=
    ⟨fun U ho hn => ((volume_properties hg).2.2.2.1 U ho hn).ne'⟩
  have hs := contMDiffOn_univ.mp hz.1
  have hn : 0 ≤ pair g (mvfderiv I z) (mvfderiv I z) :=
    fun y => (sq_nonneg _).trans_eq (covectorLength_sq hg _ y)
  have h : sharp g (mvfderiv I z) x = 0 := by
    by_contra hx
    have hp : pair g (mvfderiv I z) (mvfderiv I z) x ≠ 0 := by
      rw [pair_eq hg]
      exact (hg.positive x _ hx).ne'
    exact he.not_gt (integral_pos_of_integrable_nonneg_nonzero
      (energy_continuous hg hs) (parts hg hs hz).1 hn hp)
  rw [← lower_sharp hg (mvfderiv I z) x,h,map_zero]

end MaximumPrinciple

open MaximumPrinciple Hilbert

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [PreconnectedSpace M]

theorem maximum_principle (hf : ContMDiff I R ∞ f)
    (hweak : ∀ z : M → ℝ, Test univ ∞ z → (∀ x, 0 ≤ z x) →
      tsupport z ⊆ {x | 0 < f x} →
      (∫ x, pair g (mvfderiv I f) (mvfderiv I z) x ∂volumeMeasure hg) ≤ 0)
    (hlevel : ∀ δ > 0, ∃ K : Set M, IsCompact K ∧ K ≠ univ ∧ ∀ x ∉ K, f x ≤ δ)
    (x : M) : f x ≤ 0 := by
  by_contra! hpos
  let δ := f x / 3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,hproper,hout⟩ := hlevel δ hδ
  let ψ := smoothPositivePart δ δ
  let z := ψ ∘ f
  have hψ := smoothPositivePart.smooth δ δ
  have hz : ContMDiff I R ∞ z := hψ.contMDiff.comp hf
  have hs : tsupport z ⊆ K ∩ {y | δ ≤ f y} := by
    apply closure_minimal _ (hK.isClosed.inter (isClosed_le continuous_const hf.continuous))
    intro y hy
    have ht : δ < f y := lt_of_not_ge fun h => hy (smoothPositivePart.zero_of_le hδ h)
    exact ⟨by_contra fun h => ht.not_ge (hout y h),ht.le⟩
  have ht : Test univ ∞ z := (test_univ z).mpr
    ⟨hz,hK.of_isClosed_subset (isClosed_tsupport z) (hs.trans inter_subset_left)⟩
  have hbound := hweak z ht (fun y => (smoothPositivePart.bounds hδ δ (f y)).1)
    (fun _ hy => hδ.trans_le (hs hy).2)
  have he : (∫ y, pair g (mvfderiv I z) (mvfderiv I z) y ∂volumeMeasure hg) ≤ 0 := by
    refine le_trans (integral_mono (parts hg hz ht).1 (parts hg hf ht).1 ?_) hbound
    intro y
    have hd : mvfderiv I z y = deriv ψ (f y) • mvfderiv I f y := chain hf hψ y
    have hr : deriv ψ (f y) ∈ Icc (0:ℝ) 1 := smoothPositivePart.deriv_range _ _ _
    have hn : 0 ≤ pair g (mvfderiv I f) (mvfderiv I f) y :=
      (sq_nonneg _).trans_eq (covectorLength_sq hg _ y)
    unfold pair at hn ⊢
    rw [hd,smul_apply,smul_eq_mul]
    apply mul_le_of_le_one_left _ hr.2
    rw [map_smul,map_smul,smul_eq_mul]
    exact mul_nonneg hr.1 hn
  obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr hproper
  have heq : z x = 0 := ((locallyConstant hz (differential_zero hg ht he)).apply_eq_of_preconnectedSpace
    x y).trans (smoothPositivePart.zero_of_le hδ (hout y hy))
  have ha : max (f x - δ) 0 - z x ≤ δ := (smoothPositivePart.bounds hδ δ (f x)).2.2
  rw [heq,sub_zero] at ha
  have hb := (le_max_left _ _).trans ha
  unfold δ at hb
  linarith

/-- A classical inequality is needed only on the positive set of the
function. Vanishing of the test elsewhere fixes the sign globally. -/
theorem maximum_principle_of_laplacian (hf : ContMDiff I R ∞ f)
    (hΔ : ∀ x, 0 < f x → 0 ≤ laplacian hg f x)
    (hlevel : ∀ δ > 0, ∃ K : Set M, IsCompact K ∧ K ≠ univ ∧ ∀ x ∉ K, f x ≤ δ) :
    ∀ x, f x ≤ 0 := by
  refine maximum_principle hg hf ?_ hlevel
  intro z hz hn hs
  rw [← neg_nonneg,← (parts hg hf hz).2]
  apply integral_nonneg
  intro x
  by_cases hx : z x = 0
  · simp [hx]
  exact mul_nonneg (hn x) (hΔ x (hs (subset_tsupport z hx)))

end Curvature.Green
