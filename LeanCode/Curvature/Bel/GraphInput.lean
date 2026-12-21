import Curvature.Bel.GraphInput.Spatial
import Curvature.Bel.GraphInput.Density
import Curvature.Bel.GraphInput.Transport
import Curvature.Bel.Balance.Initial

/-!
# Input trace on the comparison graph

Lemma 19.43 (`st:fd021-1:graph-input`). The zero set defining the
input face and the prescribed graph can meet without coinciding on
any open neighbourhood. Project the restricted measures separately
and use agreement of tangent spaces almost everywhere.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.OpenData

open GraphInput

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P)

local notation "D₀" => A.data.face c.graph

theorem graph_project :
    (∫⁻ p in D₀, ENNReal.ofReal (max (A.data.action c.graph A.V p) 0) ∂A.data.σ c.graph) =
      ∫⁻ y in Prod.snd '' D₀, ENNReal.ofReal (max (A.data.action c.graph A.V (R.height y,y)) 0) := by
  let G (y : ChartSpace) := (R.height y,y)
  let F (p : ChartPoint) := ENNReal.ofReal (max (A.data.action c.graph A.V p) 0)
  have he (p) (hp : p ∈ D₀) : G p.2 = p :=
    Prod.ext ((show p ∈ R.initial from (A.face_graph ▸ hp : p ∈ c.D ∩ R.initial).2).2).symm rfl
  have hs : Prod.snd '' D₀ ⊆ R.projection := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,A.face_O hp,rfl⟩
  have hg : ContinuousOn G (Prod.snd '' D₀) :=
    (R.height_smooth.continuousOn.mono hs).prodMk continuousOn_id
  have hk := A.data.compact_face c.graph
  have hf : ContinuousOn F D₀ := by
    have hc := (A.data.continuous_action c.graph A.smooth.continuousOn).mono
      (show D₀ ⊆ A.data.W c.graph from inter_subset_right.trans (A.data.Z_sub _))
    exact ENNReal.continuous_ofReal.comp_continuousOn (hc.sup continuousOn_const)
  have hd : AEMeasurable (F ∘ G) (MeasureTheory.volume.restrict (Prod.snd '' D₀)) := by
    apply ContinuousOn.aemeasurable _ (hk.image continuous_snd).measurableSet
    refine hf.comp hg ?_
    rintro _ ⟨p,hp,rfl⟩
    rwa [he p hp]
  have hi : InjOn Prod.snd D₀ := by
    intro x hx y hy hxy
    exact (he x hx).symm.trans ((congrArg G hxy).trans (he y hy))
  have hj : ∀ p ∈ D₀, |fderiv ℝ (A.data.f c.graph) p (1,0)| = 1 := by
    intro p hp
    rw [A.derivative_graph hp]
    simp
  have hm := A.data.spatial c.graph hk inter_subset_right hj hi
  rw [← hm] at hd
  change (∫⁻ p in D₀, F p ∂A.data.σ c.graph) =
    ∫⁻ y in Prod.snd '' D₀, (F ∘ G) y
  rw [← hm,lintegral_map' hd measurable_snd.aemeasurable]
  exact lintegral_congr_ae ((ae_restrict_mem hk.measurableSet).mono fun p hp =>
    congrArg F (he p hp).symm)

theorem graph_input (hP : ChartSmooth R.O P)
    (hpos : ∀ p ∈ R.O, ∀ X, R.futureCausal p X → 0 ≤ P p X) :
    (∫ p in D₀, max (A.data.action c.graph A.V p) 0 ∂A.data.σ c.graph) =
      (∫ p in c.D ∩ R.initial, P p (R.T₀ p) ∂R.initialMeasure) ∧
    (∫ p in c.D ∩ R.initial, P p (R.T₀ p) ∂R.initialMeasure) ≤
      ∫ p in R.initial, P p (R.T₀ p) ∂R.initialMeasure := by
  have hc := (A.data.continuous_action c.graph A.smooth.continuousOn).sup
    (continuousOn_const (c := (0 : ℝ)))
  have hi := A.data.integrable_face c.graph hc
  have hn : ∀ p ∈ R.initial, 0 ≤ P p (R.T₀ p) :=
    fun p hp => hpos p hp.1.1 _ (graph_causal hp)
  have hr := R.initial_integrable hP
  constructor
  · have hh : ∀ᵐ p ∂R.initialMeasure.restrict (c.D ∩ R.initial), 0 ≤ P p (R.T₀ p) :=
      (ae_restrict_mem (c.compact.measurableSet.inter R.initial_compact.measurableSet)).mono
        fun p hp => hn p hp.2
    have hy : ∀ᵐ p ∂(A.data.σ c.graph).restrict D₀, 0 ≤ max (A.data.action c.graph A.V p) 0 :=
      .of_forall fun _ => le_max_right _ _
    rw [integral_eq_lintegral_of_nonneg_ae hy hi.aestronglyMeasurable,integral_eq_lintegral_of_nonneg_ae hh hr.integrableOn.aestronglyMeasurable,
      A.graph_project,← transport A hP (graph_density A hpos),Region.initialMeasure,
      Measure.restrict_restrict_of_subset inter_subset_right,A.face_graph]
  · exact setIntegral_mono_set hr.integrableOn
      ((ae_restrict_mem R.initial_compact.measurableSet).mono hn) inter_subset_right.eventuallyLE

end Curvature.Bel.OpenData
