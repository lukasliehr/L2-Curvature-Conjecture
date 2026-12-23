import Curvature.Atoms.Sheet.SameRange
import Curvature.Optical.SignedPhase.Areas
import Curvature.Strategy.Framed.Product
import Curvature.Strategy.Provisional.Broad

/-!
# The two measures of a signed face

For `st:fd152-2:flux`. The flux (B2) uses the measure `n dt dA_t` of the level `u_σ = σc` on the
product manifold, the broad bounds use the measure `n dt dA_t` of the face `{v_σ = c}` in
coordinates. Both section areas are the induced area of the same regular level in the slice, so
the two measures correspond under the inclusion of the product.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "S₃" => 𝓘(ℝ,Space)

section Surface

variable {n : ℕ} {P P' : Type*} [TopologicalSpace P] [ChartedSpace R₂ P]
    [IsManifold 𝓘(ℝ,R₂) ∞ P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    [TopologicalSpace P'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P']
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ P'] [MeasurableSpace P'] [BorelSpace P']
    [SecondCountableTopology P']

/-- Embedded surfaces with the same range carry the same induced area. The dimension of the second
model is only propositionally equal to two. -/
private theorem surface_area (hn : n = 2) {i : P → Space} {k : P' → Space}
    (hi : ContMDiff 𝓘(ℝ,R₂) S₃ ∞ i)
    (hk : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) S₃ ∞ k)
    (ei : Topology.IsEmbedding i) (ek : Topology.IsEmbedding k)
    (di : ∀ q, Function.Injective (mfderiv 𝓘(ℝ,R₂) S₃ i q))
    (dk : ∀ q, Function.Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) S₃ k q))
    (he : range i = range k) {g g' : BilinearField S₃ Space} (hG : g = g')
    (hg : IsRiemannian 𝓘(ℝ,R₂) (inducedField 𝓘(ℝ,R₂) S₃ i g))
    (hh : IsRiemannian 𝓘(ℝ,EuclideanSpace ℝ (Fin n))
      (inducedField 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) S₃ k g')) :
    (hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ)).map i =
      (hh.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin n) ℝ)).map k := by
  subst hn
  subst hG
  obtain ⟨e,h,hm⟩ := Atoms.exists_isometry (EuclideanSpace.basisFun (Fin 2) ℝ) hi hk ei ek di dk
    he hg hh
  refine (congrArg (fun f => Measure.map f _) h.symm).trans ?_
  refine (Measure.map_map hk.continuous.measurable hm.measurable).symm.trans ?_
  exact congrArg (Measure.map k) hm.map_eq

private theorem volume_congr {G G' : BilinearField 𝓘(ℝ,R₂) P} (hg : IsRiemannian 𝓘(ℝ,R₂) G)
    (hg' : IsRiemannian 𝓘(ℝ,R₂) G') (he : G = G') :
    hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) =
      hg'.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) := by
  subst G'
  rfl

end Surface

variable {S : ℝ} {B : Framed S} (Q : PhasePair B) (hS : S ≤ 1) (hv : B.Vacuum) (hm : B.Maximal)
    (σ : Sign) (θ : Sphere) (c : ℝ) {t : ℝ}

/-- The section area of the level `u_σ = σc` of the product is the area `dA_t` of the section
`{v_σ(t,·,ω) = c}` of the slice. -/
theorem sectionArea_slice (ht : t ∈ Icc 0 S) :
    ((Q.signed σ θ).sectionArea t (σ.val*c)).map Prod.snd =
      faceArea (Q.transported hS hv hm) σ θ c t := by
  let T := Q.transported hS hv hm
  let r : B.times := ⟨t,ht⟩
  let a : ℝ := -σ.val*(σ.val*c)
  have h := (Q.signed σ θ).null
  have R := PhaseSlab.regular (T.phase σ) (t := t) (θ := θ) ht (mem_univ θ)
  have hL : (Q.signed σ θ).sectionArea t (σ.val*c) =
      (h.area r a).map (h.sectionInclusion r a) := h.sectionMeasure_eq r a
  have hD : inducedField S₃ Optical.NormalizedPhase.Interval.model (slice r) B.field =
      T.slab.h t := by
    funext x
    exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
      B.slice_metric r x v w
  rw [hL,Measure.map_map measurable_snd (h.section_embedding r a).continuous.measurable,faceArea,
    PhaseSlab.sectionArea_eq (T.phase σ) ht (mem_univ θ)]
  letI := (h.embedded r a).charted
  letI := (h.embedded r a).manifold
  letI := (R.embedded (-c)).charted
  letI := (R.embedded (-c)).manifold
  have hg := (h.embedded r a).smooth_metric_of_positive (h.toTemporalSlab.slice_metric r)
  have hA : h.area r a =
      hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) :=
    volume_congr (h.section_metric r a) hg (h.section_metric_eq r a)
  have hr : range (Subtype.val : h.sectionDomain r a → Space) =
      range (Subtype.val : Coarea.RegularLevel.level univ
        (fun x => (T.phase σ).u (t,x,θ)) (-c) → Space) := by
    rw [Subtype.range_val,Subtype.range_val]
    ext x
    have hs := Dispersive.Rays.TransportedDatum.sign_sq σ
    have h₁ : -σ.val * Q.u σ (t,x,θ) = a ↔ -(σ.val * Q.u σ (t,x,θ)) = -c := by
      rw [show a = -c by linear_combination (-c) * hs,neg_mul]
    exact and_congr_right fun _ => h₁
  rw [hA]
  exact surface_area (by simp) (h.embedded r a).inclusion_smooth
    (R.embedded (-c)).inclusion_smooth Topology.IsEmbedding.subtypeVal
    Topology.IsEmbedding.subtypeVal (h.embedded r a).inclusion_injective_deriv
    (R.embedded (-c)).inclusion_injective_deriv hr hD hg (R.induced (-c))

theorem incl_measurableEmbedding (B : Framed S) :
    MeasurableEmbedding (incl : B.times × Space → Event) := by
  refine incl_embedding.measurableEmbedding ?_
  have h : range (incl : B.times × Space → Event) = Icc 0 S ×ˢ univ := by
    ext p
    exact ⟨fun ⟨q,hq⟩ => hq ▸ ⟨q.1.property,mem_univ _⟩,fun hp => ⟨(⟨p.1,hp.1⟩,p.2),rfl⟩⟩
  rw [h]
  exact measurableSet_Icc.prod .univ

/-- The measure `n dt dA_t` of the level `u_σ = σc` on the product is the bulk measure of the face
`{v_σ = c}` over the whole interval. -/
theorem face_map : (Q.face σ θ (σ.val*c)).map incl =
    faceMeasure (Q.transported hS hv hm) σ θ c S := by
  have hi : Measurable (incl : B.times × Space → Event) := incl_embedding.continuous.measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hi,lintegral_faceMeasure _ σ θ c le_rfl hf]
  refine (Q.lintegral_face σ θ _ (hf.comp hi)).trans ?_
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have hn : Measurable fun x : Space => ENNReal.ofReal (B.n (t,x)) :=
    (Framed.slice_smooth B.lapse_smooth ht).continuous.measurable.ennreal_ofReal
  have hg : Measurable fun x : Space => ENNReal.ofReal (B.n (t,x)) * f (t,x) :=
    hn.mul (hf.comp measurable_prodMk_left)
  change _ = ∫⁻ x, ENNReal.ofReal (B.n (t,x)) * f (t,x)
    ∂faceArea (Q.transported hS hv hm) σ θ c t
  rw [← sectionArea_slice Q hS hv hm σ θ c ht,lintegral_map hg measurable_snd]
  refine lintegral_congr_ae (((Q.signed σ θ).sectionArea_time t).mono fun q hq => ?_)
  have hq' : incl q = (t,q.2) := Prod.ext hq rfl
  change f (incl q) * ENNReal.ofReal (B.n (incl q)) = _
  rw [hq',mul_comm]

/-- Lebesgue norms on a face in the two descriptions. -/
theorem eLpNorm_face {F : Type*} [NormedAddCommGroup F] (f : Event → F) (q : ℝ≥0∞) :
    eLpNorm f q (faceMeasure (Q.transported hS hv hm) σ θ c S) =
      eLpNorm (f ∘ incl) q (Q.face σ θ (σ.val*c)) := by
  rw [← face_map]
  exact (incl_measurableEmbedding B).eLpNorm_map_measure

end Curvature.Strategy.Provisional
