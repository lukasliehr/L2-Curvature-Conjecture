import Curvature.Introduction.Development
import Curvature.Geometry.Time.Ends
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Real time differentiation of the normal product

Lemma 1.14 (`st:ff001-1:time`). The interval `[0,b]` carries the charts
of a manifold with boundary, with the inward coordinate `b-s` at the
upper end. The time tangent is specified by its value one under the
differential of the real inclusion. Compose the product with the
projection of the real line onto `[0,b]` to compare the differential
on the product manifold with the within-derivative in real time.
-/

open Filter Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature

/-- The attained ends of a nondegenerate closed interval. -/
theorem Time.Interval.ends_closed {J : Time.Interval} {b : ℝ} (hb : 0 < b)
    (hJ : J.carrier = Icc 0 b) : J.ends = {0,b} := by
  ext x
  rw [J.ends_iff,hJ,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro (h|h)
    · exact .inl (h.unique (isLeast_Icc hb.le))
    · exact .inr (h.unique (isGreatest_Icc hb.le))
  · rintro (rfl|rfl)
    · exact .inl (isLeast_Icc hb.le)
    · exact .inr (isGreatest_Icc hb.le)

namespace Temporal
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
local notation "𝓑" => ModelWithCorners.prod (𝓡∂ 1) 𝓘(ℝ,X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} {b : ℝ}

/-- The product as a map on the manifold with boundary `[0,b] × Σ`. -/
def closedProduct (b : ℝ) (F : ℝ × N → M) (z : Icc (0:ℝ) b × N) : M := F (z.1.val,z.2)

theorem Space.boundary_caps [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace X (Leaf J t s)]
    (h : Space I g J t) (hb : 0 < b) (hJ : J.carrier = Icc 0 b) :
    I.boundary M = t ⁻¹' {0} ∪ t ⁻¹' {b} := by
  rw [h.boundary_eq,Time.Interval.ends_closed hb hJ,biUnion_pair]

variable [hb : Fact (0 < b)]

/-- The real time tangent exists and is unique at every time, also at
the two ends. -/
theorem time_tangent (s : Icc (0:ℝ) b) :
    ∃! τ : TangentSpace (𝓡∂ 1) s,
      mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (Subtype.val : Icc (0:ℝ) b → ℝ) s τ = (1:ℝ) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (Subtype.val : Icc (0:ℝ) b → ℝ) s
  let e : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) s)
  have he : L e = 1 := mfderiv_subtype_coe_Icc_one s
  have hn : e ≠ 0 := fun h => by
    rw [h,map_zero] at he
    exact zero_ne_one he
  refine ⟨e,he,fun τ hτ => ?_⟩
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one (finrank_euclideanSpace_fin (𝕜 := ℝ)) hn τ
  have hL : L τ = 1 := hτ
  rw [← hc,map_smul,he,smul_eq_mul,mul_one] at hL
  rw [← hc,hL,one_smul]

/-- Open representatives of the product in the real time coordinate
give smoothness on the manifold with boundary. -/
theorem closedProduct_smooth [IsManifold I ∞ M] [IsManifold S ∞ N] (hJ : J.carrier = Icc 0 b)
    (hc : Continuous fun z : J × N => F (z.1.val,z.2))
    (hF : ∀ χ ∈ maximalAtlas S ∞ N, ∀ s ∈ J.carrier, ∀ x ∈ χ.source, ∀ a,
      F (s,x) ∈ (extChartAt I a).source → ∃ R : LabelRep I J F χ a, (s,χ x) ∈ R.D) :
    ContMDiff 𝓑 I ∞ (closedProduct b F) := by
  have hc' : Continuous (closedProduct b F) := hc.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk fun z : Icc (0:ℝ) b × N =>
      hJ.ge z.1.property).prodMk continuous_snd)
  rintro ⟨s,x⟩
  let χ := chartAt X x
  have hχ := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source X x
  let a := F (s.val,x)
  obtain ⟨R,hR⟩ := hF χ hχ s.val (hJ.ge s.property) x hx a (mem_extChartAt_source a)
  refine contMDiffAt_iff_target.mpr ⟨hc'.continuousAt,?_⟩
  let f : Icc (0:ℝ) b × N → ℝ × X := fun z => (z.1.val,χ z.2)
  have hf : ContMDiffAt 𝓑 𝓘(ℝ,ℝ × X) ∞ f (s,x) :=
    ((contMDiff_subtype_coe_Icc.comp contMDiff_fst) (s,x)).prodMk_space
      ((contMDiffAt_of_mem_maximalAtlas hχ hx).comp (s,x) contMDiffAt_snd)
  have hr : ContMDiffAt 𝓑 𝓘(ℝ,E) ∞ (R.f ∘ f) (s,x) :=
    (R.smooth.contDiffAt (R.isOpen.mem_nhds hR)).contMDiffAt.comp (s,x) hf
  refine hr.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds (R.isOpen.mem_nhds hR),
    continuous_snd.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hx)] with z hz hz'
  exact (R.agrees z.1.val (hJ.ge z.1.property) z.2 hz' hz).symm

variable [IsManifold I ∞ M] [IsManifold S ∞ N]

omit hb in
/-- Along each label the path has the clock velocity as its derivative
within the interval, one sided at both ends. -/
theorem Parametrization.real_derivative (P : Parametrization I g J t F) (hJ : J.carrier = Icc 0 b)
    (s : Icc (0:ℝ) b) (x : N) :
    HasMFDerivWithinAt 𝓘(ℝ,ℝ) I (fun r => F (r,x)) (Icc 0 b) s.val
      (ContinuousLinearMap.toSpanSingleton ℝ
        (lapse I g t (F (s.val,x)) • normal I g t (F (s.val,x)))) := by
  have hs : s.val ∈ J.carrier := hJ.ge s.property
  have h := ((P.path_regular x).mdifferentiableOn one_ne_zero s.val hs).hasMFDerivWithinAt
  refine (h.congr_mfderiv ?_).mono hJ.ge
  exact ContinuousLinearMap.ext_ring ((P.path_velocity hs x).trans (one_smul ℝ _).symm)

/-- The differential on the product manifold in the time direction. -/
theorem Parametrization.time_differential (P : Parametrization I g J t F)
    (hJ : J.carrier = Icc 0 b) {s : Icc (0:ℝ) b} {x : N}
    (hF : MDifferentiableAt 𝓑 I (closedProduct b F) (s,x)) :
    mfderiv 𝓑 I (closedProduct b F) (s,x) ((1 : TangentSpace (𝓡∂ 1) s),(0 : TangentSpace S x)) =
      lapse I g t (F (s.val,x)) • normal I g t (F (s.val,x)) := by
  let c : Icc (0:ℝ) b → M := fun r => closedProduct b F (r,x)
  have hi : MDifferentiableAt (𝓡∂ 1) 𝓑 (fun r : Icc (0:ℝ) b => (r,x)) s :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h₁ : mfderiv (𝓡∂ 1) I c s (1 : TangentSpace (𝓡∂ 1) s) =
      mfderiv 𝓑 I (closedProduct b F) (s,x)
        ((1 : TangentSpace (𝓡∂ 1) s),(0 : TangentSpace S x)) := by
    have h := mfderiv_comp s hF hi
    rw [mfderiv_prod_left] at h
    exact DFunLike.congr_fun h (1 : TangentSpace (𝓡∂ 1) s)
  have h₂ : HasMFDerivWithinAt 𝓘(ℝ,ℝ) I (c ∘ projIcc 0 b hb.out.le) (Icc 0 b) s.val
      (ContinuousLinearMap.toSpanSingleton ℝ
        (lapse I g t (F (s.val,x)) • normal I g t (F (s.val,x)))) := by
    refine (P.real_derivative hJ s x).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact congrArg (fun q : Icc (0:ℝ) b => F (q.val,x)) (projIcc_of_mem hb.out.le hr)
    · exact congrArg (fun q : Icc (0:ℝ) b => F (q.val,x)) (projIcc_val hb.out.le s)
  rw [← h₁,← mfderivWithin_comp_projIcc_one,
    h₂.mfderivWithin ((uniqueDiffOn_Icc hb.out) _ s.property).uniqueMDiffWithinAt]
  exact one_smul ℝ _

/-- Lemma 1.14 for a smooth normal parametrization over `[0,b]`. -/
theorem Parametrization.real_time [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace X (Leaf J t s)]
    (P : Parametrization I g J t F) (h : Space I g J t) (hJ : J.carrier = Icc 0 b)
    (hF : ContMDiff 𝓑 I ∞ (closedProduct b F)) :
    I.boundary M = t ⁻¹' {0} ∪ t ⁻¹' {b} ∧
    ∀ (s : Icc (0:ℝ) b) (x : N) (τ : TangentSpace (𝓡∂ 1) s),
      mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (Subtype.val : Icc (0:ℝ) b → ℝ) s τ = (1:ℝ) →
      mfderiv 𝓑 I (closedProduct b F) (s,x) (τ,(0 : TangentSpace S x)) =
        lapse I g t (F (s.val,x)) • normal I g t (F (s.val,x)) ∧
      HasMFDerivWithinAt 𝓘(ℝ,ℝ) I (fun r => F (r,x)) (Icc 0 b) s.val
        (ContinuousLinearMap.toSpanSingleton ℝ
          (mfderiv 𝓑 I (closedProduct b F) (s,x) (τ,(0 : TangentSpace S x)))) := by
  refine ⟨h.boundary_caps hb.out hJ,fun s x τ hτ => ?_⟩
  obtain rfl : τ = (1 : TangentSpace (𝓡∂ 1) s) :=
    (time_tangent s).unique hτ (mfderiv_subtype_coe_Icc_one s)
  have he := P.time_differential hJ (hF.mdifferentiable (by simp) (s,x))
  refine ⟨he,?_⟩
  rw [he]
  exact P.real_derivative hJ s x

end Temporal

namespace Development
open Harmonic (X)
open Temporal (Leaf closedProduct)

local notation "S" => 𝓘(ℝ,X)
local notation "𝓑" => ModelWithCorners.prod (𝓡∂ 1) 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {b : ℝ} [hb : Fact (0 < b)]

/-- The product of a smooth development is smooth on the manifold with
boundary, through both of its caps. -/
theorem smooth_closedProduct (hd : d.Smooth) (hJ : J.carrier = Icc 0 b) :
    ContMDiff 𝓑 I ∞ (closedProduct b F) := by
  refine Temporal.closedProduct_smooth (J := J.toDomain) hJ d.product.embedding.continuous ?_
  intro χ hχ s hs x hx a ha
  obtain ⟨R,hR⟩ := (d.smooth_product hd).2.1.chart χ hχ s hs x hx a ha
  exact ⟨⟨R.D,R.f,R.isOpen,R.smooth,R.maps,R.agrees⟩,hR⟩

end Development
end Curvature
