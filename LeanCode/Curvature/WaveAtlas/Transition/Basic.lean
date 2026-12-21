import Curvature.Registration.GaugeUniqueness
import Curvature.Einstein.NormalFlow.Field

/-!
# Vacuum normal products with harmonic time

Lemma `st:a15-collar:transition`. All hypotheses are localized to
the open domain in the four Cartesian coordinates. Only the time
coordinate is required to solve a wave equation.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.WaveAtlas.Transition

open Einstein
open Sobolev (axis Domain)
open Registration
open Registration.Gauge (cap cone Clock Field)
local notation "Ω" => Einstein.NormalFlow.slab


structure NormalMetric (O : Set X) (g : Field) : Prop where
  smooth : ContDiffOn ℝ ∞ g O
  units : MapsTo g O regular
  vacuum : ∀ x ∈ O, Chart.ricci (metric g) x = 0
  clock : Clock O g
  time : ∀ x ∈ O, (g x).val 0 0 < 0
  space : ∀ x ∈ O, (spatial (g x).val).PosDef
  shift : ∀ x ∈ O, ∀ v : X, v 0 = 0 → metric g x (axis 0) v = 0

def Speed (O : Set X) (g : Field) (C : ℝ) :=
  ∀ x ∈ O, ∀ v : X, metric g x v v ≤ 0 → ‖spacePart v‖ ≤ C * |v 0|

variable {O : Set X} {g h : Field} {x : X} {T d b r C D a : ℝ} {U : Set (Domain 3)}

theorem slab_open (T : ℝ) (ho : IsOpen U) : IsOpen (Ω T U) :=
  (isOpen_Ioo.prod ho).preimage spacetime.symm.continuous

theorem NormalMetric.zero_shift (hg : NormalMetric O g) (hx : x ∈ O) (i : Fin 3) :
    (g x).val 0 i.succ = 0 := by
  rw [← metric_axis]
  exact hg.shift _ hx _ (by simp [axis])

theorem NormalMetric.datum (hg : NormalMetric O g) (ho : IsOpen O) (hs : cap b r ⊆ O) :
    Gauge.Datum O b r g :=
  ⟨ho,hs,hg.smooth,hg.units,fun _ hx _ => hg.vacuum _ hx,fun _ hx => hg.time _ (hs hx),
    fun _ hx => hg.space _ (hs hx)⟩

theorem coefficient_eq {x : X} (he : ∀ u v, metric g x u v = metric h x u v) :
    g x = h x := by
  apply Subtype.ext
  ext i j
  rw [← metric_axis,← metric_axis]
  exact he _ _

theorem axis_time : (axis 0 : X) 0 = 1 := by simp [axis]

theorem clock_derivative {H : X → X} {c : ℝ}
    (ho : IsOpen O) (hs : ContDiffOn ℝ ∞ H O) (he : ∀ x ∈ O, H x 0 = c * x 0)
    (hx : x ∈ O) (v : X) : (fderiv ℝ H x v) 0 = c * v 0 := by
  let L : X →L[ℝ] ℝ := c • EuclideanSpace.proj 0
  have hh : (fun y => H y 0) =ᶠ[𝓝 x] L := (ho.eventually_mem hx).mono fun _ hy => he _ hy
  rw [← Gauge.project_deriv ((hs.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)),
    hh.fderiv_eq,L.fderiv]
  rfl

end Curvature.WaveAtlas.Transition
