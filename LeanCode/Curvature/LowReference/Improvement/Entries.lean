import Curvature.LowReference.Forcing.Forcing
import Curvature.LowReference.Prefix.LeafBounds
import Curvature.LowReference.Prefix.Remainder
import Curvature.LowReference.Prefix.ScreensFaces
import Curvature.ProductSlab.ShortWave.Entry
import Curvature.Strategy.PrefixWaves.Data

/-!
# The entries of the potential on the wave product

For Lemma `st:fd180-2:uniform`. The wave operator of the wave product of a geometry is the operator
of its framed product in the labels. So the graph path of an independent entry `U` of the potential
and the element `F = □U` of the source space form an entry in the sense of Theorem
`st:a25-short-atoms:wave`. The common chart has the Sobolev constant `C_S = K_W` for complex
scalars, and the leaf bounds give `N_n = ‖dn‖_{L^∞_tL³} ≤ C_Lm`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature

open Bel (ChartPoint)
open Optical.Lapse
open Optical.Lapse.Framed (len)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The wave operator on the wave product is the one of the framed product. -/
theorem Strategy.Provisional.Geometry.labelled_box {S d : ℝ} (G : Strategy.Provisional.Geometry S d)
    {u : ChartPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S)) :
    (G.labelled.setting G.labelled.full).box (u ∘ incl) = G.box u ∘ incl :=
  funext fun q => (congrFun (G.labelled_pulled.box_map
    (Framed.setting_smooth (B := G.toFramed) hu)) q).trans
      (Framed.setting_box (hm := G.maximal) hu (G.labelled.into G.labelled.full q))

namespace NormalRecord

open Angular (Space)
open Initial.Annulus (Parameters)
open ProductSlab (HomForcing RealPath stripTime)
open Restart.Completed (Graph HomOne leafVolume)
open Strategy (Pair)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {L : Low p} {μ : Multipliers L} {ε : ℝ} {N : Record.{u} μ ε}

/-- The entry `U` with its graph path and the element `F = □U` of the source space. -/
theorem Record.wave_entry {θ : Ioc (0:ℝ) 1} {a : Fin 3 × Pair} {y : C(Icc 0 N.S, Graph θ)}
    {F : HomForcing 0 N.S}
    (hy : RealPath N.datum.geometry.labelled.toFramed N.datum.geometry.labelled.full
      (N.potentials a ∘ incl) y)
    (hF : Realizes F (N.waveEntry a.1 a.2.val.1 a.2.val.2)) :
    ProductSlab.Entry N.datum.geometry.labelled.toFramed (N.potentials a ∘ incl) y F where
  smooth := hy.smooth
  position := hy.position
  velocity := hy.velocity
  source := by
    have he : (fun z => N.potentialMatrix a.1 z a.2.val.1 a.2.val.2) = N.potentials a :=
      funext fun z => N.potentialMatrix_pair a.1 a.2 z
    have hb : (N.datum.geometry.labelled.setting N.datum.geometry.labelled.full).box
        (N.potentials a ∘ incl) = N.waveEntry a.1 a.2.val.1 a.2.val.2 ∘ incl := by
      refine (N.datum.geometry.labelled_box (N.potential_labels a)).trans ?_
      exact congrArg (fun U : ChartPoint → ℝ => N.datum.framed.box U ∘ incl) he.symm
    have hm : Measure.map Subtype.val N.datum.geometry.labelled.full.dt = stripTime 0 N.S :=
      map_comap_subtype_coe measurableSet_Icc volume
    have h : ∀ᵐ t ∂Measure.map Subtype.val N.datum.geometry.labelled.full.dt,
        (F t).value =ᵐ[volume]
          fun x => ((N.waveEntry a.1 a.2.val.1 a.2.val.2 (t,x) : ℝ) : ℂ) := by
      rw [hm]
      exact hF
    rw [hb]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).ae_map_iff.mp h

namespace WaveRecord

variable {w : WaveChoices L} (H : WaveRecord w N) {t : ℝ}
include H

/-- The Sobolev bound for complex scalars on every leaf with the constant `C_S = K_W`. -/
theorem sobolev (ht : t ∈ Icc 0 N.S) (v : HomOne) :
    ProductSlab.valueSize (N.datum.geometry.labelled.leaf t) v ≤ ENNReal.ofReal w.K *
      ProductSlab.gradientSize (N.datum.geometry.labelled.leaf t) v := by
  rw [N.datum.geometry.labelled.leaf_apply N.datum.geometry.labelled.full ht]
  exact (H.wave.chart.complex_completion ⟨t,ht⟩).1 v

/-- The slices of the lapse gradient of the chart are those of the framed product. -/
theorem slope_slice (ht : t ∈ Icc 0 N.S) :
    eLpNorm (fun x => H.wave.chart.cut.whole.gradLength H.wave.chart.cut.whole.n (t,x)) 3
      (leafVolume fun x => H.wave.chart.cut.whole.leaf (t,x)) =
        N.datum.framed.leafSize t 3 (N.datum.framed.ds N.datum.framed.n) := by
  have hl : (fun x : Space => H.wave.chart.cut.whole.leaf (t,x)) =
      fun x => N.datum.framed.g (t,x) := funext fun x =>
    (H.wave.chart.cut.whole_leaf (t,x)).trans
      (congrFun (Strategy.PrefixWaves.labelled_leaf N.datum.geometry ht) x)
  have hn : (fun y : Space => H.wave.chart.cut.whole.n (t,y)) =
      fun y => N.datum.framed.n (t,y) := funext fun y => N.normalData.product_lapse ht y
  have hg (x : Space) : H.wave.chart.cut.whole.gradLength H.wave.chart.cut.whole.n (t,x) =
      len (N.datum.framed.ds N.datum.framed.n) (t,x) := by
    refine Eq.trans ?_ (N.datum.framed.length_slice N.datum.framed.lapse_smooth ht x)
    exact congrArg₂ Restart.Completed.length (congrFun hl x)
      (congrArg (fun f : Space → ℝ => fderiv ℝ f x) hn)
  rw [hl,N.datum.framed.metricFamily.leafVolume_eq ht]
  exact congrArg (fun f : Space → ℝ => eLpNorm f 3 (N.datum.framed.leaf t)) (funext hg)

/-- The bound `N_n ≤ C_Lm` from the leaf estimates. -/
theorem slope_le {C : ℝ} (h : N.LeafBounds C) :
    H.wave.chart.cut.whole.slope ≤ ENNReal.ofReal (C * N.q.m) := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (H.slope_slice ht).trans_le (h.parts ht).2.2.1

end WaveRecord
end NormalRecord
end Curvature
