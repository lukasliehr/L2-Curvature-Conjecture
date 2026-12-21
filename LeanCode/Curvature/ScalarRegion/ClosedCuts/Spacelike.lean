import Curvature.ScalarRegion.ClosedCuts.Causal
import Curvature.Bel.GraphInput.Spatial

/-!
# Projection of the two spacelike faces

Lemma 124.6 (`st:fm187-1:closed-scalar-cuts`). Project each closed
face onto its actual set of spatial coordinates. Both Jacobians equal
one for the auxiliary level measures. No transversality between the
two faces is required.
-/

open Filter MeasureTheory Module Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel

namespace CutData

variable (R : CutData) {P : ChartPoint → row}

def initial (P : ChartPoint → row) (x : ChartSpace) := P (R.graph x) (R.T₀ x)
def graphFlux (P : ChartPoint → row) := ∫ x in R.core, R.initial P x ∂R.graphVolume

structure Good (P : ChartPoint → row) : Prop where
  smooth : ∀ p ∈ R.Ω ∪ R.Γ, Germ R.O p P
  pos : ∀ p ∈ R.Ω ∪ R.Γ, ∀ Y, causal (R.g p) (R.T p) Y → 0 ≤ P p Y

theorem union_subset : R.Ω ∪ R.Γ ⊆ R.O :=
  Set.union_subset (fun _ h => h.1) (image_subset_iff.mpr R.graph_sub)

namespace Good

variable {R : CutData} (hP : R.Good P)
include hP

theorem continuous : ContinuousOn P (R.Ω ∪ R.Γ) :=
  Germ.continuous R.union_subset hP.smooth

theorem continuous_initial : ContinuousOn (R.initial P) R.B :=
  (hP.continuous.comp R.continuous_graph (fun x hx => Or.inr ⟨x,hx,rfl⟩)).clm_apply
    R.continuous_normal

theorem initial_nonneg {x : ChartSpace} (hx : x ∈ R.B) : 0 ≤ R.initial P x := by
  have hn := (R.graph_unit x hx).trans_lt neg_one_lt_zero
  exact hP.pos _ (Or.inr ⟨x,hx,rfl⟩) _ ⟨fun h => by simp [h] at hn,hn.le,R.graph_future x hx⟩

end Good

theorem graph_integral (f : ChartSpace → ℝ) :
    (∫ x in R.core, f x ∂R.graphVolume) = ∫ x in R.core, R.graphDensity x * f x := by
  have hw := (R.graphDensity_continuous.mono R.core_subset).aemeasurable
    (μ := (volume : Measure ChartSpace)) measurableSet_closedBall
  rw [graphVolume,restrict_withDensity measurableSet_closedBall,
    Measure.restrict_restrict_of_subset R.core_subset,
    integral_withDensity_eq_integral_toReal_smul₀ hw.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_closedBall fun _ hx =>
    congrArg (· * _) (ENNReal.toReal_ofReal (R.graphDensity_pos (R.core_subset hx)).le)

end CutData

namespace Cut

variable {R : CutData} (c : Cut R) {P : ChartPoint → row} (A : R.Extension P)

abbrev slice : Set ChartSpace := {x | (c.b,x) ∈ c.D}

def topFlux (P : ChartPoint → row) :=
  ∫ x in c.slice, P (c.b,x) (R.T (c.b,x)) ∂R.μ c.b

theorem project {i : c.Index} (F : ChartPoint → ℝ) (f : ChartSpace → ℝ)
    (hi : InjOn Prod.snd (c.data.face i))
    (hd : ∀ p ∈ c.data.face i, |fderiv ℝ (c.f i) p timeAxis| = 1)
    (hc : ContinuousOn f (Prod.snd '' c.data.face i))
    (he : ∀ p ∈ c.data.face i, F p = f p.2) :
    (∫ p in c.data.face i, F p ∂c.data.σ i) = ∫ x in Prod.snd '' c.data.face i, f x := by
  have hk := c.data.compact_face i
  have hm := c.data.spatial i hk inter_subset_right hd hi
  have hf := hc.aestronglyMeasurable (μ := (volume : Measure ChartSpace))
    (hk.image continuous_snd).measurableSet
  rw [← hm] at hf
  rw [← hm,integral_map measurable_snd.aemeasurable hf]
  exact setIntegral_congr_fun hk.measurableSet he

theorem top_time {p : ChartPoint} (hp : p ∈ c.data.face c.top) : p.1 = c.b :=
  (sub_eq_zero.mp hp.2.2).symm

theorem top_project : Prod.snd '' c.data.face c.top = c.slice := by
  ext x
  constructor
  · rintro ⟨⟨t,x⟩,hp,rfl⟩
    have he : t = c.b := c.top_time hp
    subst t
    exact c.face_D hp
  · intro hx
    exact ⟨(c.b,x),⟨c.data_D.ge hx,c.contains hx.1,sub_self _⟩,rfl⟩

theorem top_compact : IsCompact c.slice :=
  c.top_project ▸ (c.data.compact_face c.top).image continuous_snd

theorem top_sub : c.slice ⊆ R.B := fun _ h => (c.subset_O h).1

theorem top_trace (hP : R.Good P) : c.output A c.top = c.topFlux P := by
  let f (x : ChartSpace) := R.leafDensity (c.b,x) * P (c.b,x) (R.T (c.b,x))
  have hc : ContinuousOn (fun x : ChartSpace => (c.b,x)) c.slice :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hs : MapsTo (fun x : ChartSpace => (c.b,x)) c.slice R.O := fun _ h => c.subset_O h
  have hh : ContinuousOn (fun x => R.leafDensity (c.b,x)) c.slice :=
    R.leafDensity_continuous.comp hc hs
  have hf : ContinuousOn f c.slice :=
    hh.mul ((hP.continuous.comp hc (fun _ h => Or.inl (c.subset h))).clm_apply
      (R.smoothT.smoothOn.continuousOn.comp hc hs))
  have hk := c.top_compact.measurableSet
  have hw := (hh.aemeasurable (μ := (volume : Measure ChartSpace)) hk).ennreal_ofReal
  have he : c.topFlux P = ∫ x in c.slice, f x := by
    rw [topFlux,CutData.μ,restrict_withDensity hk,
      Measure.restrict_restrict_of_subset c.top_sub,
      integral_withDensity_eq_integral_toReal_smul₀ hw
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact setIntegral_congr_fun hk fun _ _ =>
      congrArg (· * _) (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
  rw [he,← c.top_project]
  refine c.project _ f (fun _ hx _ hy h => Prod.ext
    ((c.top_time hx).trans (c.top_time hy).symm) h)
      (fun p _ => by rw [c.derivative_top]; norm_num [timeAxis]) (c.top_project.symm ▸ hf) ?_
  rintro ⟨t,x⟩ hp
  have ht : t = c.b := c.top_time hp
  subst t
  have ho := c.face_O hp
  dsimp only [f]
  rw [c.action A hp,c.derivative_top,mul_neg,neg_neg,
    R.current_time ho,R.leaf_factor ho]
  have hn := R.lapse _ ho
  field_simp

theorem graph_time {p : ChartPoint} (hp : p ∈ c.data.face c.graph) : R.graph p.2 = p :=
  Prod.ext (sub_eq_zero.mp hp.2.2).symm rfl

theorem graph_project : Prod.snd '' c.data.face c.graph ⊆ R.core := by
  rintro _ ⟨p,hp,rfl⟩
  exact R.core_of_mem (c.subset (c.face_D hp))

theorem graph_pair {x : ChartSpace} (hx : x ∈ R.B) :
    R.density (R.graph x) *
      graphRow (fderiv ℝ R.h x) (R.current P (R.graph x)) =
      R.graphDensity x * R.initial P x := by
  have he := R.current_pair (R.graph_sub hx) P (R.T₀ x)
  rw [R.symm (R.graph_sub hx),R.normal_row (p := R.graph x) (R.graph_ortho x hx)] at he
  rw [R.graph_factor hx,CutData.initial,← neg_eq_iff_eq_neg.mpr he]
  ring

theorem graph_trace (hP : R.Good P) : c.input A c.graph ≤ R.graphFlux P := by
  let f := fun x => R.graphDensity x * R.initial P x
  have hf : ContinuousOn f R.core :=
    (R.graphDensity_continuous.mul hP.continuous_initial).mono R.core_subset
  have hn (x) (hx : x ∈ R.core) : 0 ≤ f x :=
    mul_nonneg (R.graphDensity_pos (R.core_subset hx)).le (hP.initial_nonneg (R.core_subset hx))
  rw [CutData.graphFlux,R.graph_integral]
  refine le_trans (b := ∫ x in Prod.snd '' c.data.face c.graph, f x) ?_
    (setIntegral_mono_set (hf.integrableOn_compact (isCompact_closedBall _ _))
      ((ae_restrict_mem measurableSet_closedBall).mono hn) c.graph_project.eventuallyLE)
  refine le_of_eq (c.project _ f (fun x hx y hy he =>
    (c.graph_time hx).symm.trans ((congrArg R.graph he).trans (c.graph_time hy)))
    (fun p hp => by rw [c.derivative_graph hp.2.1,graphRow_apply]; simp)
      (hf.mono c.graph_project) ?_)
  intro p hp
  have hx := (c.face_O hp).1
  have he := graph_pair (R := R) (P := P) hx
  rw [c.graph_time hp] at he
  rw [c.action A hp,c.derivative_graph hp.2.1,he,max_eq_left (hn _ (R.core_of_mem
    (c.subset (c.face_D hp))))]

end Cut
end Curvature.ScalarRegion
