import Curvature.WaveAtlas.Local.Zero
import Curvature.WaveAtlas.Transition
import Curvature.Einstein.Cap.Normal.Pull

/-!
# Relabeling a normal flow on a common spatial patch

The domain U for `st:fd203-3:local` need not itself be covered
by the smaller overlap. Its two spatial maps are defined into the
original charts, and the flows stay inside the vacuum regions.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime spacePart metric Sym)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

namespace Local
open Sobolev (axis)
open Einstein.NormalFlow (slab box)
open Einstein.CanonicalData (Field sliceIn)
open Einstein.Cap.Normal (pulled)

structure Label {Λ T J : ℝ} {Ω : Set X} {h k : Field} {G : Einstein.X → Sym 4}
    (P : Patch Λ T J Ω h k G) (U : Set X) where
  e : OpenPartialHomeomorph X X
  source : e.source = U
  smooth : ContDiffOn ℝ ∞ e e.source
  inverse : ContDiffOn ℝ ∞ e.symm e.target
  openSet : IsOpen Ω
  inside : ∀ t ∈ Ioo (-T) T, ∀ x ∈ U, P.Y (t,e x) ∈ Ω

namespace Label
variable {Λ T J : ℝ} {Ω U : Set X} {h k : Field} {G : Einstein.X → Sym 4}
    {P : Patch Λ T J Ω h k G} (A : Label P U) {z : Einstein.X} {x : X} {p : ℝ × X}

include A

theorem open_base : IsOpen U := by rw [← A.source]; exact A.e.open_source

def chart : OpenPartialHomeomorph Einstein.X Einstein.X :=
  (spacetime.symm.toHomeomorph.transOpenPartialHomeomorph
    ((OpenPartialHomeomorph.refl ℝ).prod A.e)).trans P.chart

theorem chart_val (z : Einstein.X) : A.chart z = P.Z (z 0,A.e (spacePart z)) := rfl

theorem chart_point (t : ℝ) (x : X) : A.chart (point t x) = P.Z (t,A.e x) := by
  rw [A.chart_val,Einstein.point_time,Einstein.spacePart_point]

theorem chart_clock (z : Einstein.X) : A.chart z 0 = z 0 := rfl

theorem chart_zero (x : X) : A.chart (point 0 x) = point 0 (A.e x) := by
  rw [A.chart_point]
  exact congrArg (point 0) (P.Y_zero _)

theorem chart_source : A.chart.source = slab T U := by
  ext z
  change (((z 0,spacePart z) ∈ (univ : Set ℝ) ×ˢ A.e.source) ∧
    (z 0,A.e (spacePart z)) ∈ P.chart.source) ↔
    z 0 ∈ Ioo (-T) T ∧ spacePart z ∈ U
  rw [P.chart_source,A.source]
  simp [box,and_comm]

theorem chart_smooth : ContDiffOn ℝ ∞ A.chart A.chart.source := by
  rw [A.chart_source]
  change ContDiffOn ℝ ∞ (fun z => P.Z (z 0,A.e (spacePart z))) (slab T U)
  have he : ContDiffOn ℝ ∞ A.e U := A.smooth.mono A.source.ge
  have ht : ContDiff ℝ ∞ spacetime.symm := spacetime.symm.contDiff
  exact P.Z_smooth.comp (ht.fst.contDiffOn.prodMk
    (he.comp ht.snd.contDiffOn (fun _ hz => hz.2))) (fun _ hz => ⟨hz.1,trivial⟩)

theorem chart_inverse : ContDiffOn ℝ ∞ A.chart.symm A.chart.target := by
  have h₁ : ContDiffOn ℝ ∞ P.chart.symm P.chart.target :=
    P.flow_setting.smooth_inverse (Flow.c Λ*T)
  have h₂ : ContDiffOn ℝ ∞ P.chart.symm A.chart.target := h₁.mono (fun _ hz => hz.1)
  exact spacetime.contDiff.comp_contDiffOn
    (h₂.fst.prodMk (A.inverse.comp h₂.snd (fun _ hz => hz.2.2)))

theorem maps : MapsTo A.chart A.chart.source (slab (2*T) Ω) := by
  rw [A.chart_source]
  intro z hz
  change z 0 ∈ Ioo (-T) T ∧ spacePart z ∈ U at hz
  change A.chart z 0 ∈ Ioo (-(2*T)) (2*T) ∧ spacePart (A.chart z) ∈ Ω
  rw [A.chart_clock,A.chart_val]
  exact ⟨Ioo_subset_Ioo (by linarith [P.time.1]) (by linarith [P.time.1]) hz.1,
    by rw [Patch.Z,Einstein.NormalFlow.Z_space]; exact A.inside _ hz.1 _ hz.2⟩

theorem wave : Forms.Setting (2*Λ) J (slab (2*T) Ω) G := by
  have hs : slab (2*T) Ω ⊆ Einstein.Iteration.openSlab (2*T) := fun _ hz => hz.1
  exact ⟨P.flow_setting.bound,P.bound,Transition.slab_open _ A.openSet,P.smooth.mono hs,
    P.region.mono_left hs,fun _ hz => P.form_setting.derivative _ (hs hz)⟩

def g := pulled (metric G) A.chart

theorem g_smooth : ContDiffOn ℝ ∞ A.g (slab T U) := by
  rw [← A.chart_source]
  exact Einstein.Cap.Normal.smooth_pulled A.wave.metric_on A.chart_smooth A.maps

theorem regular : MapsTo A.g (slab T U) Einstein.regular := by
  rw [← A.chart_source]
  exact Einstein.Cap.Normal.regular_pulled A.wave.metric_on A.chart_smooth A.chart_inverse A.maps

theorem pullback : Chart.MetricPullbackOn A.chart (metric A.g) (metric G)
    (slab T U) (slab T U) (slab (2*T) Ω) := by
  rw [← A.chart_source]
  exact Einstein.Cap.Normal.pullback A.wave.metric_on A.chart_smooth A.chart_inverse A.maps

theorem chart_time (hz : z ∈ slab T U) :
    fderiv ℝ A.chart z (axis 0) = Einstein.NormalFlow.V G (A.chart z) := by
  obtain ⟨t,x,rfl⟩ : ∃ t x, point t x = z := ⟨_,_,Einstein.point_spacePart z⟩
  have ht := (Einstein.NormalFlow.point_mem.mp hz).1
  have hh : HasDerivAt (fun s => point s x) (axis 0) t := by
    rw [← Einstein.spacetime_time]
    exact spacetime.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hd := ((A.pullback.contDiffAt hz).differentiableAt (by simp)).hasFDerivAt
  have h₁ := hd.comp_hasDerivAt t hh
  have h₂ := P.flow_setting.Z_derivative (P.flow_mem ht (A.e x))
  rw [A.chart_point]
  exact h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun s => A.chart_point s x))

theorem chart_deriv (hz : z ∈ slab T U) (u : Einstein.X) :
    fderiv ℝ A.chart z u 0 = u 0 := by
  have h := Transition.clock_derivative (H := A.chart) (c := 1) A.pullback.source.isOpen
    A.pullback.smooth (fun y _ => by rw [A.chart_clock,one_mul]) hz u
  rwa [one_mul] at h

end Label
end Local
end Curvature.WaveAtlas
