import Curvature.Initial.GraphMeasures.Region

/-!
# Graph coordinates on the image

For `st:fd067-1:graph-measures`, compactness of the time interval
gives continuity of the inverse on the closed slab. Its interior
derivatives agree with the phase formulas of the increasing graph.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.GraphMeasures.Data
open Parabolic.Graph
open Continuity (times box region a)

variable {b : ℝ} {g : Field} {f dt : Label → ℝ} (h : Data b g f dt)
include h

theorem injective : InjOn (Φ f) (box b) := h.time.injective h.positive

theorem continuous_inverse : ContinuousOn (labels (times b) f) (region b f) := by
  let L := labels (times b) f
  intro x hx
  have hr : ∀ᶠ z in 𝓝[region b f] x, z ∈ region b f := self_mem_nhdsWithin
  have hm : ∀ᶠ z in 𝓝[region b f] x, L z ∈ box b := hr.mono fun _ hz => labels_mem hz
  have hy : Tendsto (fun z => (L z).2) (𝓝[region b f] x) (𝓝 (horizontal x)) :=
    (horizontal.continuous.continuousWithinAt (x := x)).congr'
      (hr.mono fun _ hz => (labels_horizontal hz).symm)
  have ht : Tendsto (fun z => (L z).1) (𝓝[region b f] x) (𝓝 (L x).1) := by
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
      (s := times b) (hm.mono fun _ hz => hz.1) ?_
    intro t ht hc
    obtain ⟨p,hp,hp'⟩ := hc.exists_seq_tendsto
    have hl : Tendsto (L ∘ p) atTop (𝓝[box b] (t,horizontal x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hp.prodMk_nhds (hy.comp hp'),hp'.eventually hm⟩
    have he : Φ f (t,horizontal x) = x :=
      tendsto_nhds_unique ((h.smooth_graph.continuousOn _ ⟨ht,trivial⟩).tendsto.comp hl)
        ((tendsto_nhdsWithin_iff.mp hp').1.congr'
          ((tendsto_nhdsWithin_iff.mp hp').2.mono fun _ hz => (labels_right hz).symm))
    exact congrArg Prod.fst (h.injective ⟨ht,trivial⟩ (labels_mem hx)
      (he.trans (labels_right hx).symm))
  rw [← show (L x).2 = horizontal x from labels_horizontal hx] at hy
  exact ht.prodMk_nhds hy

theorem speed_eq_dt {w : Label} (hw : w ∈ strip (Ioo (-2) b)) :
    speed f w = dt w :=
  ((h.derivative w.1 (Ioo_subset_Icc_self hw.1) w.2).hasDerivAt
    (Icc_mem_nhds hw.1.1 hw.1.2)).deriv

theorem rising : Rising (Ioo (-2) b) f where
  open_set := isOpen_Ioo
  interval := ordConnected_Ioo
  smooth := h.smooth.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  positive w hw := (h.speed_eq_dt hw).symm ▸ h.positive w ⟨Ioo_subset_Icc_self hw.1,trivial⟩

theorem interior_lapse {w : Label} (hw : w ∈ strip (Ioo (-2) b)) :
    a g f dt w = (gradientLength g (phase 0 (Ioo (-2) b) f) (Φ f w))⁻¹ := by
  rw [← h.rising.lapse_length 0 h.definite hw,h.rising.lapse_value g hw,h.speed_eq_dt hw]
  rfl

end Curvature.Initial.GraphMeasures.Data
