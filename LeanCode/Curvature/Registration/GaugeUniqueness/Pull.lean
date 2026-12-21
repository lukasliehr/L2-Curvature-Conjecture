import Curvature.Registration.GaugeUniqueness.Inverse
import Curvature.Geometry.MetricTransport

/-!
# The metric in a harmonic chart

Use the pullback by the inverse chart on the open target. At the cap
the inverse differential is the identity. Differentiating the pullback
therefore relates the first jet of the new metric to the first jet of
the original metric and the second jet of the inverse chart.

See `st:registration:gauge-uniqueness`.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.Gauge

open Einstein
open Sobolev (axis Domain)


def changed (g : Field) (e : Map) (x : X) : Sym 4 :=
  symmetric (Matrix.of fun i j =>
    metric g (e.symm x) (fderiv ℝ e.symm x (axis i)) (fderiv ℝ e.symm x (axis j)))
    (Matrix.IsSymm.ext fun i j => RicciCoordinates.form_symm (Einstein.symm (g (e.symm x)))
      (fderiv ℝ e.symm x (axis j)) (fderiv ℝ e.symm x (axis i)))

theorem changed_apply (g : Field) (e : Map) (x : X) (i j : Fin 4) :
    (changed g e x).val i j =
      metric g (e.symm x) (fderiv ℝ e.symm x (axis i)) (fderiv ℝ e.symm x (axis j)) := rfl

theorem metric_changed (g : Field) (e : Map) (x u v : X) :
    metric (changed g e) x u v =
      metric g (e.symm x) (fderiv ℝ e.symm x u) (fderiv ℝ e.symm x v) := by
  let L := fderiv ℝ e.symm x
  let Q : Chart.Form X := (L.precomp ℝ).comp ((metric g (e.symm x)).comp L)
  have he : metric (changed g e) x = Q := by
    refine axis_ext fun i => axis_ext fun j => ?_
    rw [metric_axis]
    exact changed_apply _ _ _ _ _
  rw [he]
  rfl

variable {O : Set X} {g h : Field} {A : Prop} {b r : ℝ} {e d : Map} {x : X}

theorem jet_metric (ho : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) (hx : x ∈ O) (a i j : Fin 4) :
    fderiv ℝ (metric g) x (axis a) (axis i) (axis j) = (jet g x a).val i j := by
  have hn := ho.mem_nhds hx
  let L : Sym 4 →L[ℝ] ℝ := (entry 4 i j).comp (selfAdjoint.submodule ℝ (Mat 4)).subtypeL
  have hd := ((hg.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hh := (((metric_smooth hg).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hl := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hh (axis i)) (axis j)
  have he := Chart.hasFDerivAt_unique_on (ho.uniqueDiffOn _ hx) hx hl
    (L.hasFDerivAt.comp x hd) (fun y _ => metric_axis g y i j)
  exact DFunLike.congr_fun he (axis a)

namespace Harmonic

variable (p : Harmonic O b r g A e)

include p

theorem pull_cap (hx : x ∈ cap 0 r) : changed g e x = g (point b (spacePart x)) := by
  apply Subtype.ext
  ext i j
  rw [changed_apply,p.inv_deriv hx,p.inv_cap hx,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply,metric_axis]

theorem changed_smooth (h : Datum O b r g) : ContDiffOn ℝ ∞ (changed g e) e.target := by
  have h₁ := (metric_smooth h.smooth).comp p.inv
    (show MapsTo e.symm e.target O from fun _ hx => p.subset (e.map_target hx))
  have h₂ := p.inv.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  exact symmetric_smooth fun i j =>
    (h₁.clm_apply (h₂.clm_apply (contDiffOn_const (c := axis i)))).clm_apply
      (h₂.clm_apply (contDiffOn_const (c := axis j)))

def zone (g : Field) (e : Map) : Set X := e.target ∩ (changed g e) ⁻¹' admissible

theorem zone_open (h : Datum O b r g) : IsOpen (zone g e) :=
  (p.changed_smooth h).continuousOn.isOpen_inter_preimage e.open_target isOpen_admissible

theorem zone_cap (h : Datum O b r g) : cap 0 r ⊆ zone g e := by
  intro y hy
  refine ⟨p.target hy,?_⟩
  rw [mem_preimage,p.pull_cap hy,← p.inv_cap hy]
  exact h.admissible_on (p.inv_mem hy)

theorem pullback (h : Datum O b r g) :
    Chart.MetricPullbackOn e.symm (metric (changed g e)) (metric g) (zone g e) (zone g e) O :=
  ⟨isMetricOn (p.zone_open h) ((p.changed_smooth h).mono inter_subset_left)
      (fun _ hz => admissible_regular hz.2),isMetricOn h.openSet h.smooth h.units,
    p.inv.mono inter_subset_left,(p.zone_open h).uniqueDiffOn,Subset.rfl,
    fun _ hx => p.subset (e.map_target hx.1),rfl,fun _ _ => metric_changed _ _ _⟩

theorem forward (h : Datum O b r g) :
    Chart.MetricPullbackOn e (metric g) (metric (changed g e))
      (e.source ∩ e ⁻¹' zone g e) e.source (zone g e) := by
  have ho := p.smooth.continuousOn.isOpen_inter_preimage e.open_source (p.zone_open h)
  refine ⟨isMetricOn e.open_source (h.smooth.mono p.subset) (h.units.mono_left p.subset),
    (p.pullback h).source,p.smooth,ho.uniqueDiffOn,inter_subset_left,fun _ hx => hx.2,rfl,?_⟩
  intro y hy u v
  have he := p.inverse_forward hy.1
  have hh (w : X) : fderiv ℝ e.symm (e y) (fderiv ℝ e y w) = w :=
    DFunLike.congr_fun he w
  rw [metric_changed, hh,hh,e.left_inv hy.1]

theorem vacuum (h : Datum O b r g) (hx : x ∈ zone g e) (hb : e.symm x 0 < b) :
    Chart.ricci (metric (changed g e)) x = 0 := by
  ext u v
  rw [(p.pullback h).ricci_map hx, h.vacuum _ ((p.pullback h).mapsTo hx) hb]
  rfl

end Harmonic
end Curvature.Registration.Gauge
