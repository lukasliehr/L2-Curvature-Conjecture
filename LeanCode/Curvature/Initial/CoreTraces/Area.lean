import Curvature.Initial.CoreAgreement.Basic
import Curvature.Initial.ShellPointwise.Basic
import Curvature.Initial.ForcedStrip.Volume.Chart

/-!
# Core area in the common horizontal coordinates

An entire level meeting the open core belongs to the interior of
the incoming time interval. In the fixed horizontal frame the two
graphs then coincide on an open set. Their pullback metrics and
area densities agree there even if the ambient metrics differ
outside the core.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CoreTraces
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Inversion (Seed)
open Bounds (GraphData)
open CoreAgreement (Match)
open SelectedCartesian (core core_open)
open ShellPointwise (area)
open ForcedStrip (Phase)
open Continuity (times)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {F : Phase}
    (d : GraphData h u) (hm : Match g F d.toRegular)
    (hQ : ∀ w, (d.coords w).Q = F.Q w) (w : Sphere) {s : ℝ} {y : Plane}

abbrev graph (s : ℝ) := EntireGraph.F (d.coords w).Q ((d.coords w).slice s)

theorem graph_eq (s : ℝ) (y : Plane) : graph d w s y = (d.coords w).chart (s,y) :=
  ((d.coords w).graph s y).symm

theorem graph_smooth (s : ℝ) : ContDiff ℝ ∞ (graph d w s) :=
  EntireGraph.smooth ((d.coords w).slice_smooth s) _

theorem graph_level (s : ℝ) (y : Plane) : u (graph d w s y,w) = s := by
  rw [graph_eq,(d.coords w).level]

include hm

theorem level_inside (hy : graph d w s y ∈ core) : s ∈ Ioo (-2:ℝ) 2 := by
  have he := (hm.phase w hy).symm.trans (graph_level d w s y)
  exact he ▸ (hm.inside w hy).2

theorem area_zero (hs : s ∉ Ioo (-2:ℝ) 2) : (area d w s).restrict core = 0 := by
  have he : graph d w s ⁻¹' core = ∅ :=
    eq_empty_of_forall_notMem fun _ hy => hs (level_inside d hm w hy)
  rw [Measure.restrict_eq_zero]
  change ((EntireGraph.chartArea (d.coords w).Q h ((d.coords w).slice s)).map
    (graph d w s)) core = 0
  rw [Measure.map_apply (graph_smooth d w s).continuous.measurable core_open.measurableSet,
    he,measure_empty]

include hQ

omit hm in
theorem foot (s : ℝ) (y : Plane) : F.foot w (graph d w s y) = y := by
  rw [Phase.foot,← hQ]
  exact EntireGraph.left_inv (d.coords w).orthogonal _ y

theorem on_graph (hy : graph d w s y ∈ core) : F.X w (s,y) = graph d w s y := by
  have he := F.X_labels w (hm.inside w hy).1
  have hu : F.u (graph d w s y,w) = s := (hm.phase w hy).symm.trans (graph_level d w s y)
  rwa [Phase.labels,hu,foot d hQ] at he

theorem on_strip (hs : s ∈ times 2) (hy : F.X w (s,y) ∈ core) :
    graph d w s y = F.X w (s,y) := by
  have he : F.X w (s,y) ∈ EntireGraph.P (d.coords w).Q ((d.coords w).slice s) := by
    rw [(d.coords w).range]
    exact (hm.phase w hy).trans (F.u_X w (z := (s,y)) ⟨hs,trivial⟩)
  obtain ⟨z,hz⟩ := he
  change graph d w s z = _ at hz
  have he' : z = y := (foot d hQ w s z).symm.trans
    ((congrArg (F.foot w) hz).trans (F.foot_X w (s,y)))
  exact he' ▸ hz

theorem preimage_eq (hs : s ∈ times 2) (E : Set Ambient) :
    graph d w s ⁻¹' (E ∩ core) = (fun z => F.X w (s,z)) ⁻¹' (E ∩ core) := by
  ext z
  simp only [mem_preimage]
  exact ⟨fun hz => by rw [on_graph d hm hQ w hz.2]; exact hz,
    fun hz => by rw [on_strip d hm hQ w hs hz.2]; exact hz⟩

theorem density_eq (hs : s ∈ times 2) (hy : graph d w s y ∈ core) :
    EntireGraph.rho (d.coords w).Q h ((d.coords w).slice s) y = F.rho g w s y := by
  have he : graph d w s =ᶠ[𝓝 y] fun z => F.X w (s,z) :=
    ((graph_smooth d w s).continuous.continuousAt.eventually (core_open.eventually_mem hy)).mono
      fun _ hz => (on_graph d hm hQ w hz).symm
  have hγ : EntireGraph.induced (d.coords w).Q h ((d.coords w).slice s) y =
      F.gamma g w s y := by
    ext i j
    rw [← RicciCoordinates.form_axis (EntireGraph.induced (d.coords w).Q h ((d.coords w).slice s) y) i j,
      ← RicciCoordinates.form_axis (F.gamma g w s y) i j,
      EntireGraph.pullback ((d.coords w).slice_smooth s),Phase.gamma,
      EntireGraph.pullback (F.slice w hs)]
    change RicciCoordinates.form (h (graph d w s y)) (fderiv ℝ (graph d w s) y _)
      (fderiv ℝ (graph d w s) y _) = _
    rw [hm.metric hy,he.fderiv_eq,he.eq_of_nhds]
    rfl
  exact congrArg (fun A : RicciCoordinates.Mat 2 => √A.det) hγ

theorem area_eq (hs : s ∈ times 2) :
    (area d w s).restrict core = (F.area g w s).restrict core := by
  have ha := (graph_smooth d w s).continuous.measurable
  have hb := (F.chart w hs).1.continuous.measurable
  apply Measure.ext
  intro E hE
  have hEc := hE.inter core_open.measurableSet
  rw [Measure.restrict_apply hE,Measure.restrict_apply hE,area,Phase.area,
    EntireGraph.area,EntireGraph.area]
  change ((EntireGraph.chartArea (d.coords w).Q h ((d.coords w).slice s)).map
    (graph d w s)) (E ∩ core) =
    ((F.chartArea g w s).map (fun z => F.X w (s,z))) (E ∩ core)
  rw [Measure.map_apply ha hEc,Measure.map_apply hb hEc,Phase.chartArea,
    EntireGraph.chartArea,EntireGraph.chartArea,withDensity_apply _ (ha hEc),
    withDensity_apply _ (hb hEc),← preimage_eq d hm hQ w hs E]
  exact setLIntegral_congr_fun (ha hEc) fun _ hy =>
    congrArg ENNReal.ofReal (density_eq d hm hQ w hs hy.2)

theorem transfer {v b : Ambient → ℝ} (he : EqOn v b core)
    {A : ℝ≥0∞} (hb : ∀ s ∈ times 2, ForcedStrip.Norms.leafLp F g w s 2 b ≤ A)
    (s : ℝ) : eLpNorm v 2 ((area d w s).restrict core) ≤ A := by
  by_cases hs : s ∈ Ioo (-2:ℝ) 2
  · have ht : s ∈ times 2 := ⟨hs.1.le,hs.2.le⟩
    rw [area_eq d hm hQ w ht]
    have ha : v =ᵐ[(F.area g w s).restrict core] b :=
      (ae_restrict_mem core_open.measurableSet).mono fun _ hx => he hx
    rw [eLpNorm_congr_ae ha]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have he' : eLpNorm b 2 (F.area g w s) = ForcedStrip.Norms.leafLp F g w s 2 b :=
      (ForcedStrip.Volume.chart_embedding w F ht).eLpNorm_map_measure
    exact he'.trans_le (hb s ht)
  · rw [area_zero d hm w hs]
    simp

end Curvature.Initial.CoreTraces
