import Curvature.Geometry.Temporal.Endpoints.Evolution
import Curvature.Geometry.Temporal.Second
import Curvature.Introduction.Development.AtlasCut
import Curvature.Terminal.Carrier.Geometry

/-!
# The transported temporal spacetime

For `cont:copy`. The leaves, flattening charts and the labelled product
are composed with the bijection. Both induced tensors agree on every full leaf.
The second tensor is recovered from the clock derivative of the metric.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Terminal.Carrier

open Harmonic (X)
open Temporal (FlatChart Leaf Parametrization Space ambient inLabels inclusion region)

local notation "S" => 𝓘(ℝ,X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] (e : N ≃ M) {J : Time.Domain} {t : M → ℝ}

/-- Corresponding full leaves. -/
def leafBack (s : J) : Leaf J (t ∘ back e) s ≃ₜ Leaf J t s where
  toFun p := ⟨back e p.val,p.property⟩
  invFun q := ⟨(back e).symm q.val,(congrArg t (back_apply_symm e q.val)).trans q.property⟩
  left_inv p := Subtype.ext (back_symm_apply e p.val)
  right_inv q := Subtype.ext (back_apply_symm e q.val)
  continuous_toFun := ((back e).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((back e).symm.continuous.comp continuous_subtype_val).subtype_mk _

@[implicit_reducible] def leafCharts [∀ s : J, ChartedSpace X (Leaf J t s)] :
    ∀ s : J, ChartedSpace X (Leaf J (t ∘ back e) s) :=
  fun s => Harmonic.SmallCarrier.inducedCharts (leafBack e s)

attribute [local instance] leafCharts

theorem leafManifold [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)] :
    ∀ s : J, IsManifold S ∞ (Leaf J (t ∘ back e) s) :=
  fun s => Harmonic.SmallCarrier.inducedManifold (leafBack e s)

attribute [local instance] leafManifold

def leafDiffeo [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (s : J) : Leaf J (t ∘ back e) s ≃ₘ^∞⟮S,S⟯ Leaf J t s :=
  Harmonic.SmallCarrier.inducedDiffeomorph (leafBack e s)

variable [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- The same flattening coordinates. -/
def flat {p : Copy e} (c : FlatChart I J t (back e p)) : FlatChart I J (t ∘ back e) p where
  e := (back e).toEquiv.transPartialEquiv c.e
  mem := c.mem
  open_source := c.open_source.preimage (back e).continuous
  continuous := c.continuous.comp (back e).continuous.continuousOn fun _ hq => hq
  continuous_inv := (back e).symm.continuous.comp_continuousOn c.continuous_inv
  W := c.W
  isOpen := c.isOpen
  target := c.target
  center := c.center
  level q hq := c.level (back e q) hq
  forward q hq a ha := by
    obtain ⟨f,U,ho,hm,hf,he⟩ := c.forward (back e q) hq (back e a) ((ext_source e a q).mp ha)
    exact ⟨f,U,ho,hm,hf,fun z hz hU => he (back e z) ((ext_source e a z).mp hz) hU⟩
  inverse q hq a ha := by
    obtain ⟨f,U,ho,hm,hf,he⟩ := c.inverse (back e q) hq (back e a) ((ext_source e a q).mp ha)
    refine ⟨f,U,ho,hm,hf,fun y hy hU => ?_⟩
    obtain ⟨h₁,h₂⟩ := he y hy hU
    have hb : back e ((back e).symm (c.e.symm y)) = c.e.symm y := back_apply_symm e _
    refine ⟨(ext_source e a _).mpr ?_,h₂.trans ?_⟩
    · exact hb.symm ▸ h₁
    · exact congrArg (extChartAt I (back e a)) hb.symm

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]

omit [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace X (Leaf J t s)]
  [∀ s : J, IsManifold S ∞ (Leaf J t s)] [IsManifold I ∞ M] [ChartedSpace H M] in
theorem inclusion_eq (s : J) :
    inclusion J (t ∘ back e) s = (back e).symm ∘ inclusion J t s ∘ leafBack e s :=
  funext fun p => (back_symm_apply e p.val).symm

theorem space (h : Space I g J t) : Space I (metric e g) J (t ∘ back e) := by
  have hj (s : J) : ContMDiff S I ∞ (inclusion J t s ∘ leafDiffeo e s) :=
    (h.slab.smooth s).comp (leafDiffeo e s).contMDiff
  refine ⟨?_,?_,extensions_id e h.atlas,fun s p => ?_⟩
  · refine ⟨h.slab.dimension,h.slab.spatial,lorentzian e h.slab.metric h.atlas,
      h.slab.clock.comp ((back_smooth e).of_le (by simp)),fun p => ?_,fun p => h.slab.values _,
      fun p => h.slab.interior (back e p),fun _ => Subtype.range_val,
      fun _ => Topology.IsEmbedding.subtypeVal,fun s => ?_,fun s p => ?_⟩
    · rw [clockSquare_map e h.slab.metric h.atlas h.slab.clock]
      exact h.slab.timelike _
    · rw [inclusion_eq]
      exact (symm_smooth e).comp (hj s)
    · have hd : mfderiv S I (inclusion J (t ∘ back e) s) p =
          (mfderiv I I (back e).symm (back e p.val)).comp
            ((mfderiv S I (inclusion J t s) (leafDiffeo e s p)).comp
              (mfderiv S S (leafDiffeo e s) p)) := by
        rw [inclusion_eq]
        refine (mfderiv_comp p ((symm_smooth e).mdifferentiable (by simp) _)
          ((hj s).mdifferentiable (by simp) p)).trans ?_
        exact congrArg _ (mfderiv_comp p ((h.slab.smooth s).mdifferentiable (by simp) _)
          ((leafDiffeo e s).mdifferentiable (by simp) p))
      rw [hd]
      exact ((diffeo (I := I) e).symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
        ((h.slab.immersion _ _).comp
          ((leafDiffeo e s).mfderivToContinuousLinearEquiv (by simp) p).injective)
  · rw [(back e).surjective.range_comp t]
    exact h.onto
  · obtain ⟨c,χ,hχ,hsrc,hval⟩ := h.flatten s (leafDiffeo e s p)
    refine ⟨flat e c,IsometricPullback.chart (leafDiffeo e s) χ,
      IsometricPullback.chart_atlas _ hχ,?_,fun q hq => hval (leafDiffeo e s q) hq⟩
    rw [IsometricPullback.chart_source,hsrc]
    rfl

section Product

variable {L : Type*} [TopologicalSpace L] [ChartedSpace X L] {F : ℝ × L → M}
    (h : Space I g J t) (P : Parametrization I g J t F)

omit [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
include h in
theorem chart_velocity (a q : Copy e) (hq : q ∈ (extChartAt I a).source) :
    chartD I a q (normalVelocity I (metric e g) (t ∘ back e) q) =
      chartD I (back e a) (back e q) (normalVelocity I g t (back e q)) := by
  have hq' := (ext_source e a q).mp hq
  rw [← normalVelocity_map e h.slab.metric h.atlas h.slab.clock q]
  have hd : chartD I a q = (chartD I (back e a) (back e q)).comp (mfderiv I I (back e) q) :=
    mfderiv_comp q (mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hq'))
      ((back_smooth e).mdifferentiable (by simp) q)
  rw [hd]
  rfl

include h P in
omit [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem parametrization :
    Parametrization I (metric e g) J (t ∘ back e) ((back e).symm ∘ F) where
  embedding := (back e).symm.isEmbedding.comp P.embedding
  onto := (back e).symm.surjective.comp P.onto
  level s hs x := (congrArg t (back_apply_symm e _)).trans (P.level s hs x)
  smooth s hs := (symm_smooth e).comp (P.smooth s hs)
  immersion s hs x := by
    have hd : mfderiv S I (ambient ((back e).symm ∘ F) s) x =
        (mfderiv I I (back e).symm (F (s,x))).comp (mfderiv S I (ambient F s) x) :=
      mfderiv_comp x ((symm_smooth e).mdifferentiable (by simp) _)
        ((P.smooth s hs).mdifferentiable (by simp) _)
    rw [hd]
    exact ((diffeo (I := I) e).symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (P.immersion s hs x)
  regular χ hχ a := by
    have h₁ : region I J ((back e).symm ∘ F) χ a = region I J F χ (back e a) := by
      ext z
      refine and_congr Iff.rfl ?_
      change (back e).symm (inLabels F χ z) ∈ (extChartAt I a).source ↔ _
      rw [ext_source,back_apply_symm]
      rfl
    have h₂ : extChartAt I a ∘ inLabels ((back e).symm ∘ F) χ =
        extChartAt I (back e a) ∘ inLabels F χ := by
      funext z
      change extChartAt I a ((back e).symm (inLabels F χ z)) = _
      rw [ext_apply,back_apply_symm]
      rfl
    rw [h₁,h₂]
    exact P.regular χ hχ _
  velocity s hs x a ha := by
    have hf : (fun r => extChartAt I a (((back e).symm ∘ F) (r,x))) =
        fun r => extChartAt I (back e a) (F (r,x)) := by
      funext r
      rw [Function.comp_apply,ext_apply,back_apply_symm]
    have ha' : F (s,x) ∈ (extChartAt I (back e a)).source := by
      simpa only [Function.comp_apply,back_apply_symm] using (ext_source e a _).mp ha
    rw [hf]
    have hv := P.velocity s hs x (back e a) ha'
    have hc := (chart_velocity e h a _ ha).trans (congrArg (fun q => chartD I (back e a) q
      (normalVelocity I g t q)) (back_apply_symm e (F (s,x))))
    exact hv.congr_deriv hc.symm

omit [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem label_metric (Q : Parametrization I (metric e g) J (t ∘ back e) ((back e).symm ∘ F))
    (s : J) : Q.metric s.val = P.metric s.val := by
  funext p
  have hc : back e ∘ ambient ((back e).symm ∘ F) s.val = ambient F s.val :=
    funext fun x => back_apply_symm e _
  have hd : mfderiv S I (back e ∘ ambient ((back e).symm ∘ F) s.val) p =
      (mfderiv I I (back e) ((back e).symm (F (s.val,p)))).comp
        (mfderiv S I (ambient ((back e).symm ∘ F) s.val) p) :=
    mfderiv_comp p ((back_smooth e).mdifferentiable (by simp) _)
      ((Q.smooth s.val s.property).mdifferentiable (by simp) p)
  ext u v
  rw [Parametrization.metric,Parametrization.metric,← hc,inducedField_apply,inducedField_apply,
    metric_apply,hd]
  rfl

end Product

end Curvature.Terminal.Carrier
