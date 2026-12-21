import Curvature.Atoms.FaceMeasure.Global
import Curvature.Atoms.WeakRegular
import Curvature.Measure.Coarea.NullSetting.Smooth

/-!
# The gradient tangent to a null section

Definition 105.2 (`st:bobo6:setting`), part (N). Subtracting the
spacelike normal component from the spatial gradient gives exactly
the pushed-forward gradient of the restriction to the section.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms
open Bel.Boundary
local notation "A" => 𝓡∂ 3
local notation "S" => 𝓘(ℝ,Plane)
local notation "R" => 𝓘(ℝ,ℝ)

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)
    [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N] {f : N → ℝ}

def spatialGradient (J : ModelWithCorners ℝ F K) (g : BilinearField J N) (t f : N → ℝ)
    (q : N) : TangentSpace J q :=
  gradient J g f q + mvfderiv J f q (normal J g t q) • normal J g t q

theorem spatial_pair (hg : SmoothMetric J g) (f : N → ℝ) (q : N) (u : TangentSpace J q)
    (hu : g q (normal J g t q) u = 0) :
    g q (spatialGradient J g t f q) u = mvfderiv J f q u := by
  rw [spatialGradient, map_add (g q), add_apply, map_smul (g q), smul_apply, hu, smul_zero,
    add_zero, hg.gradient_pairing]

theorem spatial_time (hg : SmoothMetric J g) (f : N → ℝ) (q : N) (ht : clockSquare J g t q < 0) :
    g q (normal J g t q) (spatialGradient J g t f q) = 0 := by
  rw [hg.symm, spatialGradient, map_add (g q), add_apply, map_smul (g q), smul_apply,
    normal_unit ht, smul_eq_mul, mul_neg_one, hg.gradient_pairing, add_neg_cancel]

theorem spatial_on_leaf {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace Y] [ChartedSpace V Y]
    [IsManifold 𝓘(ℝ,V) ∞ Y] {i : Y → N}
    (hg : SmoothMetric J g) (ht : ∀ q, clockSquare J g t q < 0)
    (hi : ContMDiff 𝓘(ℝ,V) J ∞ i) (hs : IsRiemannian 𝓘(ℝ,V) (inducedField 𝓘(ℝ,V) J i g))
    (hk : ∀ y, LinearMap.range (mfderiv 𝓘(ℝ,V) J i y).toLinearMap =
      LinearMap.ker (mvfderiv J t (i y)).toLinearMap)
    (hf : SmoothScalar J f) (y : Y) :
    mfderiv 𝓘(ℝ,V) J i y (gradient 𝓘(ℝ,V) (inducedField 𝓘(ℝ,V) J i g) (f ∘ i) y) =
      spatialGradient J g t f (i y) := by
  have hmem : spatialGradient J g t f (i y) ∈
      LinearMap.range (mfderiv 𝓘(ℝ,V) J i y).toLinearMap := by
    rw [hk]
    have H := spatial_time hg f _ (ht (i y))
    rw [normal, map_smul (g _), smul_apply, hg.gradient_pairing, smul_eq_mul] at H
    exact (mul_eq_zero.mp H).resolve_left (neg_ne_zero.mpr (lapse_pos (ht _)).ne')
  obtain ⟨u,hu⟩ := hmem
  change mfderiv 𝓘(ℝ,V) J i y u = _ at hu
  refine Eq.trans (congrArg (mfderiv 𝓘(ℝ,V) J i y) (?_ : u = _).symm) hu
  apply hs.toSmoothMetric.gradient_unique
  intro v
  have hv : mfderiv 𝓘(ℝ,V) J i y v ∈ LinearMap.ker (mvfderiv J t (i y)).toLinearMap :=
    (hk y).le ⟨v,rfl⟩
  rw [inducedField_apply, hu, spatial_pair hg _ _ _ (hg.normal_orthogonal hv)]
  exact (mfderiv_comp_apply y (hf.mdifferentiable _) (hi.mdifferentiable (by simp) _) v).symm

namespace NullFace

def screenGradient (f : N → ℝ) (p : M) : TangentSpace J (j p) :=
  let Z := spatialGradient J g t f (j p)
  Z - g (j p) Z (h.Nfield p) • h.Nfield p

include h

theorem smooth_screen (hf : SmoothScalar J f) (r : N) : ContMDiffOn A 𝓘(ℝ,F) ∞
    (fun p => chartD J r (j p) (h.screenGradient f p)) (j ⁻¹' (extChartAt J r).source) := by
  have ht := h.metric.toSmoothMetric.smooth_normal h.clock h.timelike
  have hs : SmoothField J (spatialGradient J g t f) :=
    Coarea.smooth_add_field (Coarea.smooth_gradient h.metric.toSmoothMetric hf)
      (Coarea.smooth_smul_field (hf.directional ht) ht)
  have hn (a : N) : ContMDiffOn A 𝓘(ℝ,F) ∞ (fun p => chartD J a (j p) (h.Nfield p))
      (j ⁻¹' (extChartAt J a).source) := by
    simp only [Nfield,map_sub]
    exact (h.smooth_generator a).sub (ht.restricted_smooth h.smooth a)
  have hp := h.smooth_pair_along (X := fun p => spatialGradient J g t f (j p))
    (Y := h.Nfield) isOpen_univ
    (fun a => (hs.restricted_smooth h.smooth a).mono inter_subset_right)
    (fun a => (hn a).mono inter_subset_right)
  simp only [screenGradient, map_sub, map_smul]
  exact (hs.restricted_smooth h.smooth r).sub ((hp.mono (subset_univ _)).smul (hn r))

variable (s : ℝ)
local notation "P" => Section (t ∘ j) s
local notation "ι" => (Subtype.val : P → M)
local notation "δ" => mfderiv S J (j ∘ ι)
local notation "γ" => inducedField S J (j ∘ ι) g

theorem screen_iff (p : P) (v : TangentSpace J (j p.val)) : letI := (h.charts s).charted
    v ∈ LinearMap.range (δ p).toLinearMap ↔
      g (j p.val) (normal J g t (j p.val)) v = 0 ∧ g (j p.val) (h.Nfield p.val) v = 0 := by
  letI := (h.charts s).charted
  letI := (h.charts s).manifold
  constructor
  · rintro ⟨w,rfl⟩
    exact h.section_orthogonal s p w
  rintro ⟨ht,hn⟩
  rw [Nfield, map_sub (g _), sub_apply, ht, sub_zero] at hn
  have hv : v ∈ LinearMap.range (mfderiv A J j p.val).toLinearMap := by
    rw [h.tangent_eq_ker]
    exact hn
  obtain ⟨u,hu⟩ := hv
  change mfderiv A J j p.val u = v at hu
  have hx : u ∈ LinearMap.range (mfderiv S A ι p).toLinearMap := by
    rw [h.section_tangent]
    have H := h.slicing.clock p.val u
    rw [hu,ht] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (neg_ne_zero.mpr (h.slicing.positive _).ne')
  obtain ⟨w,hw⟩ := hx
  refine ⟨w,?_⟩
  rw [mfderiv_comp _ (h.smooth.mdifferentiable (by simp) _)
    ((h.charts s).smooth.mdifferentiable (by simp) p)]
  exact (congrArg (mfderiv A J j p.val) hw).trans hu

theorem screen_gradient (hf : SmoothScalar J f) (p : P) : letI := (h.charts s).charted
    δ p (gradient S γ (f ∘ (j ∘ ι)) p) = h.screenGradient f p.val := by
  letI := (h.charts s).charted
  letI := (h.charts s).manifold
  have hv : h.screenGradient f p.val ∈ LinearMap.range (δ p).toLinearMap := by
    rw [h.screen_iff]
    obtain ⟨ht,hn,_⟩ := h.normal_field p.val
    constructor
    · rw [screenGradient, map_sub, map_smul, ht, smul_zero, sub_zero,
        spatial_time h.metric.toSmoothMetric _ _ (h.timelike _)]
    · rw [screenGradient, map_sub, map_smul, hn, smul_eq_mul, mul_one, h.metric.symm, sub_self]
  obtain ⟨u,hu⟩ := hv
  change δ p u = _ at hu
  refine Eq.trans (congrArg (δ p) (?_ : u = _).symm) hu
  apply (h.section_metric s).toSmoothMetric.gradient_unique
  intro v
  obtain ⟨ht,hn⟩ := h.section_orthogonal s p v
  erw [inducedField_apply, hu, screenGradient, map_sub (g _), sub_apply, map_smul (g _),
    smul_apply, hn, smul_zero, sub_zero, spatial_pair h.metric.toSmoothMetric _ _ _ ht]
  exact (mfderiv_comp_apply p (hf.mdifferentiable _)
    ((h.section_smooth s).mdifferentiable (by simp) p) v).symm

end NullFace
end Curvature.Atoms
