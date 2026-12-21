import Curvature.Geometry.NormalEvolution
import Curvature.Measure.ChartDensity.Induced
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Ambient metric germs in a vector space

For `st:fd010-1:normal-velocity`, the ambient manifold can have faces
but the interior evolution takes place in an open metric chart. Extend
the metric germ at its centre to the whole model vector space by
composing its coefficients with a smooth map into a small ball that
fixes a smaller neighbourhood. Invertibility is retained everywhere.
-/

open Filter Metric Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Interior

open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : E → Form E} {U : Set E} {x : E}

private theorem smooth_retraction (ho : IsOpen U) (hx : x ∈ U) :
    ∃ r : E → E, ContDiff ℝ ∞ r ∧ (∀ y, r y ∈ U) ∧ r =ᶠ[𝓝 x] id := by
  obtain ⟨ρ,hρ,hs⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨f,hf,_,hd,_,hx'⟩ := exists_contDiff_tsupport_subset (n := ⊤) (ball_mem_nhds x hρ)
  let c := fun z => Real.smoothTransition (2 * f z)
  have hc : ContDiff ℝ ∞ c := Real.smoothTransition.contDiff.comp (contDiff_const.mul hd)
  refine ⟨fun z => x + c z • (z-x),contDiff_const.add (hc.smul (contDiff_id.sub contDiff_const)),
    ?_,?_⟩
  · intro y
    by_cases h : f y = 0
    · simpa [c,h] using hx
    · exact hs ((convex_ball x ρ).add_smul_sub_mem (mem_ball_self hρ)
        (hf (subset_tsupport f h)) ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩)
  · have hh : (1:ℝ) < 2 * f x := by rw [hx']; norm_num
    filter_upwards [((continuous_const.mul hd.continuous).continuousAt).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hh)] with y hy
    change x + Real.smoothTransition (2 * f y) • (y - x) = y
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * f y from le_of_lt hy),one_smul,add_sub_cancel]

theorem extend (hB : IsMetricOn B U) (hx : x ∈ U) :
    ∃ (C : E → Form E) (V : Set E), IsMetricOn C univ ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ EqOn C B V := by
  obtain ⟨r,hr,hu,he⟩ := smooth_retraction hB.isOpen hx
  obtain ⟨V,hv,hv',hm⟩ := _root_.mem_nhds_iff.mp he
  refine ⟨B ∘ r,V,⟨isOpen_univ,hB.smooth.comp hr.contDiffOn (fun y _ => hu y),
    fun y _ => hB.symm _ (hu y),fun y _ => hB.invertible _ (hu y)⟩,hv',hm,?_,?_⟩
  · intro y hy
    exact (show r y = y from hv hy) ▸ hu y
  · exact fun _ hy => congrArg B (hv hy)

local notation "I" => 𝓘(ℝ,E)

/-- The manifold metric corresponding to a globally defined field on
the model space. -/
abbrev field (B : E → Form E) : BilinearField I E := fun x => B x

omit [FiniteDimensional ℝ E] in
theorem chartD_apply (a p v : E) : chartD I a p v = v := by
  change mfderiv I I (id : E → E) p v = v
  rw [mfderiv_id]
  rfl

theorem chartMetric_eq (B : E → Form E) (a : E) :
    chartMetric I (field B) a = B := by
  funext p
  ext u v
  have he := chartMetric_map I (field B) (a := a) (p := p) (by rw [extChartAt_model_space_eq_id]; exact mem_univ _) u v
  rw [chartD_apply,chartD_apply] at he
  exact he

theorem smooth (hB : IsMetricOn B univ) : SmoothMetric I (field B) := by
  refine ⟨fun p => hB.symm p (mem_univ _),fun p => (hB.invertible p (mem_univ _)).injective,?_⟩
  intro p a hp i j
  refine ⟨univ,_,isOpen_univ,mem_univ _,
    (hB.smooth.clm_apply (contDiffOn_const (c := Module.finBasis ℝ E i))).clm_apply
      (contDiffOn_const (c := Module.finBasis ℝ E j)),?_⟩
  rw [chartMetric_eq]
  exact fun _ _ => rfl

theorem representative (hB : IsMetricOn B univ) (p : E) :
    MetricRepresentative I (field B) p p B univ := by
  refine ⟨mem_extChartAt_source p,mem_univ _,hB,?_⟩
  rw [chartMetric_eq]
  exact fun _ _ => rfl

theorem four_eq (hB : IsMetricOn B univ) (x u v w z : E) :
    (smooth hB).four x u v w z = curvatureValue B x u v w z := by
  rw [SmoothMetric.four,(smooth hB).jet_eq (chartExtensions_of_smooth contMDiff_id)
    (representative hB x)]
  change curvatureValue B x (chartD I x x u) (chartD I x x v) (chartD I x x w)
    (chartD I x x z) = _
  rw [chartD_apply,chartD_apply,chartD_apply,chartD_apply]

theorem ricci_eq (hB : IsMetricOn B univ) (x u v : E) :
    (smooth hB).ricciValue x u v = ricci B x u v := by
  have he := (smooth hB).ricciValue_on (chartExtensions_of_smooth contMDiff_id)
    (representative hB x) (mem_extChartAt_source x) (mem_univ _) u v
  rw [chartD_apply,chartD_apply] at he
  exact he

end Curvature.Temporal.Interior
