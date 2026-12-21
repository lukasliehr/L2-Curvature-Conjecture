import Curvature.Graph.Ordered.Trace.Pointwise
import Curvature.Graph.SmoothMap.Realization

/-!
# Pointwise maximality on the working cover

The final trace assertion of `st:a15-graph:ordered` uses the
actual geometric representative of the graph equation. Once the
height is smooth in the spatial labels, the weak trace and the
classical trace agree everywhere as a consequence of continuity
and equality almost everywhere.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Ordered

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Weighted.Elliptic (JacobiData chart_ae)
open SmoothMap (rep height)
open CoefficientFormula (timelike timelike_open)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A)
    {δ : ℝ} (D : JacobiData Y)
    (he : D.endChart = Z.E.Φ) (hr : D.core.R₀ = Z.params.R)
    (hd : δ ∈ Ico (-1/2:ℝ) 0) (hs : -1/2 < δ) (d : D.Member (P.metric α) (P.k α))
    (hc : Z.E.Controlled (P.g α) Z.params.Λ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

theorem weak_trace_zero {z : SmoothMap.Parameter D δ} (hz : z ∈ SmoothMap.U Z D hd)
    (hroot : SmoothMap.F O α D he hr hd hs d hc z = 0) (i : Strip.Index Z) :
    let f := height Z.selection D hd d i z
    let Ω := Labels.working Z.selection i
    weakMean (Strip.metric O α i) (Strip.path O α i) f (Graph.second Ω f) =ᵐ[Weighted.vol Ω] 0 := by
  intro f Ω
  have hw := SmoothMap.weak_mean O α D he hr hd hs d hc hz i
  rw [hroot] at hw
  have hy : d.atlas.yRepr δ 0 =ᵐ[d.atlas.μ] 0 := by
    simpa only [zero_smul] using d.atlas.y_smul δ 0 0
  have hy' := (chart_ae (P.metric α) (Labels.label_atlas Z.selection i)).mp (ae_restrict_of_ae hy)
  exact hw.symm.trans (hy'.filter_mono (ae_mono (Measure.restrict_mono_set _
    (Labels.working_target Z.selection i))))

theorem trace_zero {z : SmoothMap.Parameter D δ} (hz : z ∈ SmoothMap.U Z D hd)
    (hroot : SmoothMap.F O α D he hr hd hs d hc z = 0)
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun y => z.fst + rep D hd d z.snd y)) (i : Strip.Index Z) :
    EqOn (mean (Strip.metric O α i) (Strip.path O α i) (height Z.selection D hd d i z)) 0
      (Labels.working Z.selection i) := by
  let f := height Z.selection D hd d i z
  let Ω := Labels.working Z.selection i
  have hu : ContDiffOn ℝ 2 f Ω :=
    ((contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (Labels.label_atlas Z.selection i)))).mono
      (Labels.working_target Z.selection i)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have he' (x) (hx : x ∈ Ω) :
      f x ∈ Strip.times Z ∧ ‖fderiv ℝ f x‖ ≤ FirstJets.slope Z.c.C Z.c.a := by
    have hh := SmoothMap.input_open Z.selection D he hr hd d hc i (Strip.width Z)
      (FirstJets.slope Z.c.C Z.c.a) hz hx
    rw [SmoothMap.input_height Z.selection D he hr hd d hc i z x hx] at hh
    exact ⟨abs_le.mp (hh.1.le.trans (half_le_self (Strip.positive Z).le)),hh.2.le⟩
  have hsub := Labels.working_sub Z.selection i
  exact classical_of_weak (FirstJets.metric_on O α i) (timelike_open O α i)
    ((Strip.path_smooth O α i).mono fun _ hz => hz.1)
    (fun z hz => FirstJets.path_mem_open O α i hz.1.1 z.2)
    (fun _ hz => hz.2) hu
    (fun y hy => ⟨⟨Strip.time_flow Z (he' y hy).1,trivial⟩,
      FirstJets.time_negative O α i (he' y hy).1 (hsub hy)⟩)
    (fun y hy => FirstJets.induced_pos O α i (he' y hy).1 (hsub hy) (he' y hy).2)
    (weak_trace_zero O α D he hr hd hs d hc hz hroot i)

end Curvature.Graph.Ordered
