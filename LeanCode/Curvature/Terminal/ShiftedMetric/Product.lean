import Curvature.Terminal.ShiftedMetric.Interval
import Curvature.Registration.ProductIsometry.Smooth
import Curvature.Geometry.NormalLapse.Differential
import Curvature.Geometry.NormalLapse.Slab

/-!
# A smooth normal product as a diffeomorphism of the interval product

For `st:fd203-1:shifted-metric`. The local open extensions of a normal
product and of its label map give a diffeomorphism of `J × N` onto the
spacetime, with the included times as boundary. Its differential sends
the real time tangent to `nT` and restricts to the leaf differentials.
The normal is orthogonal to the leaves, so the metric is block diagonal.
-/

open Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.ShiftedMetric

open Harmonic (X)
open Time (halfModel)
open Temporal (Parametrization SmoothInverse)
open NormalLapse (leaf)
open Atlas (differential)
attribute [local instance] Time.Domain.charts Time.Domain.manifold
local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "S₃" => 𝓘(ℝ,X)

/-- The model of a product of an interval with a three-manifold. -/
abbrev model := halfModel.prod 𝓘(ℝ,X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] [IsManifold S₃ ∞ N]
    {J : Time.Domain} {g : BilinearField I M} {t : M → ℝ} {F : ℝ × N → M}
    (P : Parametrization I g J t F) (hP : NormalLapse.Product (V := X) I g J t F)
    (hQ : SmoothInverse I t P.label)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
include hQ in
theorem label_smooth : ContMDiff I S₃ ∞ P.label := by
  have hc : Continuous P.label := continuous_snd.comp P.homeo.symm.continuous
  intro p
  obtain ⟨φ,U,ho,hm,hφ,he⟩ := hQ (chartAt X (P.label p)) (chart_mem_maximalAtlas _) p
    (mem_chart_source _ _) p (mem_extChartAt_source p)
  refine contMDiffAt_iff_target.mpr ⟨hc.continuousAt,?_⟩
  have h₁ : ContMDiffAt I S₃ ∞ ((fun q => (φ q).2) ∘ extChartAt I p) p :=
    ((contDiff_snd.contDiffAt.comp _ (hφ.contDiffAt (ho.mem_nhds hm))).contMDiffAt).comp p
      contMDiffAt_extChartAt
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    (continuousAt_extChartAt (I := I) p).preimage_mem_nhds (ho.mem_nhds hm)] with q hq hU
  exact (congrArg Prod.snd (he q hq hU).2).symm

/-- The product map on the actual product manifold. -/
def forward (F : ℝ × N → M) (q : J × N) : M := F (q.1.val,q.2)

/-- Real time and a label chart. -/
private def coordinates (χ : OpenPartialHomeomorph N X) (q : J × N) : ℝ × X := (q.1.val,χ q.2)

omit [IsManifold S₃ ∞ N] in
private theorem coordinates_deriv {χ : OpenPartialHomeomorph N X}
    (hχ : χ ∈ maximalAtlas S₃ ∞ N) {q : J × N} (hq : q.2 ∈ χ.source) :
    HasMFDerivAt model 𝓘(ℝ,ℝ × X) (coordinates χ) q
      (((dv q.1).comp (.fst ℝ (TangentSpace halfModel q.1) (TangentSpace S₃ q.2))).prod
        ((differential hχ hq : TangentSpace S₃ q.2 →L[ℝ] X).comp
          (.snd ℝ (TangentSpace halfModel q.1) (TangentSpace S₃ q.2)))) := by
  have h₁ := ((val_smooth (J := J)).mdifferentiable (by simp) q.1).hasMFDerivAt
  have h₂ := ((contMDiffAt_of_mem_maximalAtlas hχ hq).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₁' := h₁.comp q (hasMFDerivAt_fst (I' := S₃) q)
  have h₂' := h₂.comp q (hasMFDerivAt_snd (I := halfModel) q)
  exact ⟨h₁'.1.prodMk h₂'.1,h₁'.2.prodMk h₂'.2⟩

omit [IsManifold S₃ ∞ N] in
private theorem coordinates_smooth {χ : OpenPartialHomeomorph N X}
    (hχ : χ ∈ maximalAtlas S₃ ∞ N) {q : J × N} (hq : q.2 ∈ χ.source) :
    ContMDiffAt model 𝓘(ℝ,ℝ × X) ∞ (coordinates χ) q :=
  ((val_smooth (J := J) q.1).comp q contMDiffAt_fst).prodMk_space
    ((contMDiffAt_of_mem_maximalAtlas hχ hq).comp q contMDiffAt_snd)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S₃ ∞ N] in
private theorem chart_eventually {χ : OpenPartialHomeomorph N X}
    (hχ : χ ∈ maximalAtlas S₃ ∞ N) {q : J × N} (hq : q.2 ∈ χ.source) {a : M}
    (R : NormalLapse.Rep I J F χ a) (hR : (q.1.val,χ q.2) ∈ R.D) :
    extChartAt I a ∘ forward F =ᶠ[𝓝 q] R.f ∘ coordinates χ := by
  filter_upwards [(coordinates_smooth hχ hq).continuousAt.preimage_mem_nhds (R.isOpen.mem_nhds hR),
    continuous_snd.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hq)] with z hz hs
  exact (R.agrees z.1 z.1.property z.2 hs hz).symm

omit [IsManifold I ∞ M] in
include hP in
theorem forward_smooth : ContMDiff model I ∞ (forward (J := J) F) := by
  intro q
  have hχ : chartAt X q.2 ∈ maximalAtlas S₃ ∞ N := chart_mem_maximalAtlas _
  obtain ⟨R,hR⟩ := hP.chart _ hχ q.1 q.1.property q.2 (mem_chart_source _ _) (forward F q)
    (mem_extChartAt_source _)
  refine contMDiffAt_iff_target.mpr ⟨hP.embedding.continuous.continuousAt,?_⟩
  exact (((R.smooth.contDiffAt (R.isOpen.mem_nhds hR)).contMDiffAt).comp q
    (coordinates_smooth hχ (mem_chart_source _ _))).congr_of_eventuallyEq
      (chart_eventually hχ (mem_chart_source _ _) R hR)

/-- The normal product as a diffeomorphism through the included ends. -/
def diffeomorphism : (J × N) ≃ₘ^∞⟮model,I⟯ M where
  toEquiv := P.homeo.toEquiv
  contMDiff_toFun := forward_smooth hP
  contMDiff_invFun := by
    have h₁ : ContMDiff I halfModel ∞ fun p => (P.homeo.symm p).1 :=
      smooth_into (by simpa only [P.fst_inverse] using hP.clock_smooth)
    exact h₁.prodMk (label_smooth P hQ)

omit [IsManifold I ∞ M] in
theorem diffeomorphism_apply (q : J × N) : diffeomorphism P hP hQ q = F (q.1.val,q.2) := rfl

include hP in
/-- The differential of the product. The time component is measured by real time. -/
theorem forward_deriv (q : J × N) (c : TangentSpace halfModel q.1) (u : TangentSpace S₃ q.2) :
    mfderiv model I (forward F) q (c,u) =
      dv q.1 c • normalVelocity I g t (leaf F q.1 q.2) + mfderiv S₃ I (leaf F q.1) q.2 u := by
  have hχ : chartAt X q.2 ∈ maximalAtlas S₃ ∞ N := chart_mem_maximalAtlas _
  have hq : q.2 ∈ (chartAt X q.2).source := mem_chart_source _ _
  have ha : forward F q ∈ (extChartAt I (forward F q)).source := mem_extChartAt_source _
  obtain ⟨R,hR⟩ := hP.chart _ hχ q.1 q.1.property q.2 hq (forward F q) ha
  apply (chartD_invertible I ha).injective
  have h₁ : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I (forward F q)) (forward F q) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have h₂ := (forward_smooth hP).mdifferentiable (by simp) q
  have h₃ : MDifferentiableAt 𝓘(ℝ,ℝ × X) 𝓘(ℝ,E) R.f (coordinates (chartAt X q.2) q) :=
    ((R.smooth.contDiffAt (R.isOpen.mem_nhds hR)).differentiableAt (by simp)).mdifferentiableAt
  have h₄ := coordinates_deriv (J := J) hχ hq
  have he := (chart_eventually hχ hq R hR).mfderiv_eq (I := model) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp q h₁ h₂,mfderiv_comp q h₃ h₄.mdifferentiableAt,h₄.mfderiv,
    mfderiv_eq_fderiv] at he
  refine (DFunLike.congr_fun he (c,u)).trans ?_
  change fderiv ℝ R.f (q.1.val,chartAt X q.2 q.2) (dv q.1 c,differential hχ hq u) =
    chartD I (forward F q) (leaf F q.1 q.2)
      (dv q.1 c • normalVelocity I g t (leaf F q.1 q.2) + mfderiv S₃ I (leaf F q.1) q.2 u)
  rw [NormalFoliation.split (dv q.1 c,differential hχ hq u),map_add,map_smul,
    R.time_deriv hP q.1.property hq hR,R.space_deriv hP hχ q.1.property hq hR,
    ContinuousLinearEquiv.symm_apply_apply,map_add,map_smul]
  rfl

include hP in
theorem forward_time (q : J × N) :
    mfderiv model I (forward F) q (timeVector q.1,(0 : TangentSpace S₃ q.2)) =
      normalVelocity I g t (forward F q) := by
  have h := forward_deriv hP q (timeVector q.1) (0 : TangentSpace S₃ q.2)
  rw [dv_timeVector,one_smul,map_zero,add_zero] at h
  exact h

include hP in
/-- The pulled back metric is `-n² dv ⊗ dv` plus the leaf metric in the labels. -/
theorem forward_metric (q : J × N) (c c' : TangentSpace halfModel q.1)
    (u u' : TangentSpace S₃ q.2) :
    inducedField model I (forward F) g q (c,u) (c',u') =
      -(lapse I g t (forward F q))^2 * (dv q.1 c * dv q.1 c') +
        inducedField S₃ I (leaf F q.1) g q.2 u u' := by
  have hs := q.1.property
  have ho (w : TangentSpace S₃ q.2) :
      g (leaf F q.1 q.2) (normalVelocity I g t (leaf F q.1 q.2))
        (mfderiv S₃ I (leaf F q.1) q.2 w) = 0 := by
    have hdt := level_tangent_in_kernel hP.clock
      ((hP.leaf_smooth hs).mdifferentiable (by simp) q.2) (hP.level q.1 hs) w
    rw [normalVelocity,map_smul (g _),smul_apply]
    exact (congrArg (_ • ·) (hP.metric.toSmoothMetric.normal_orthogonal hdt)).trans (smul_zero _)
  have ho' (w : TangentSpace S₃ q.2) :
      g (leaf F q.1 q.2) (mfderiv S₃ I (leaf F q.1) q.2 w)
        (normalVelocity I g t (leaf F q.1 q.2)) = 0 :=
    (hP.metric.toSmoothMetric.symm _ _ _).trans (ho w)
  have hn : g (leaf F q.1 q.2) (normalVelocity I g t (leaf F q.1 q.2))
      (normalVelocity I g t (leaf F q.1 q.2)) = -(lapse I g t (leaf F q.1 q.2))^2 := by
    rw [normalVelocity,map_smul (g _),smul_apply,map_smul,normal_unit (hP.timelike _),
      smul_eq_mul,smul_eq_mul]
    ring
  change g (forward F q) (mfderiv model I (forward F) q (c,u))
    (mfderiv model I (forward F) q (c',u')) = _
  rw [forward_deriv hP,forward_deriv hP]
  change g (leaf F q.1 q.2)
      (dv q.1 c • normalVelocity I g t (leaf F q.1 q.2) + mfderiv S₃ I (leaf F q.1) q.2 u)
      (dv q.1 c' • normalVelocity I g t (leaf F q.1 q.2) + mfderiv S₃ I (leaf F q.1) q.2 u') =
    -(lapse I g t (leaf F q.1 q.2))^2 * (dv q.1 c * dv q.1 c') +
      g (leaf F q.1 q.2) (mfderiv S₃ I (leaf F q.1) q.2 u) (mfderiv S₃ I (leaf F q.1) q.2 u')
  simp only [map_add,map_smul,add_apply,smul_apply,ho,ho',hn,smul_eq_mul]
  ring

end Curvature.Terminal.ShiftedMetric
