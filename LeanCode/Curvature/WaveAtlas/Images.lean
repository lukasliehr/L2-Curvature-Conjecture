import Curvature.WaveAtlas.Images.Radii
import Curvature.WaveAtlas.Images.Equations
import Curvature.WaveAtlas.Images.Transport

/-!
# Wave coordinates with fixed margins

Lemma `st:fd203-3:images`. The real time and the three wave
coordinates solve the intrinsic scalar wave equation of the
product metric on the whole extended label domain. The spatial
and time bounds, image inclusions and vacuum extensions use the
same assigned chart, also on the restricted end.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Assignments

open Harmonic (X)
open Einstein (point spacePart)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R H Λ M T J a t : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    (D : Assignments L E) (Q : PatchFamily P C T J) (ha : 0 < a) (hT : 2*a < T)
    (hc : Flow.c Λ*T ≤ r/32) (α : A) (k : D.Label)


variable {g : BilinearField A₄ (OpenSlab a Y)}
    (hG : Q.Representation a ha α g)

include hT hc hG

theorem harmonic (p : OpenSlab a Y) (hp : p.2 ∈ D.domain k) (i : Fin 4) :
    hG.lorentz.toSmoothMetric.wave (fun q => D.chart Q a ha α k q i) p = 0 := by
  let e := D.chart Q a ha α k
  have hh : p ∈ e.source := (D.chart_source Q ha hT α k).symm.le hp
  have hu : MapsTo (D.G Q α k) (Einstein.Iteration.openSlab (2*T)) Einstein.regular :=
    fun _ hz => (D.metric_region Q α k hz).1
  have hm : MapsTo e e.source (Einstein.Iteration.openSlab (2*T)) :=
    fun _ hz => D.target_slab Q ha hT α k (e.map_source hz)
  have he := chart_wave hG.lorentz.toSmoothMetric e.open_source (D.chart_smooth Q ha α k)
    (by simp [Harmonic.X]) (Einstein.Iteration.isOpen_openSlab _) (D.metric_smooth Q α k) hu hm
    (fun q hq => D.pull Q ha hT α k hG q ((D.chart_source Q ha hT α k).le hq)) hh i
  exact he.trans ((D.target_wave Q ha hT hc α k (e.map_source hh)).2 i)

theorem images :
    let e := D.chart Q a ha α k
    e.source = {p | p.2 ∈ D.domain k} ∧ ContMDiffOn A₄ D₄ ∞ e e.source ∧
    ContMDiffOn D₄ A₄ ∞ e.symm e.target ∧
    (∀ p ∈ e.source, e p = D.assigned Q α k (place p)) ∧
    (∀ p ∈ e.source, ∀ u v, g p u v = Einstein.metric (D.G Q α k) (e p)
      (mvfderiv A₄ e p u) (mvfderiv A₄ e p v)) ∧
    (∀ p ∈ e.source, ∀ i : Fin 4, hG.lorentz.toSmoothMetric.wave (fun q => e q i) p = 0) ∧
    (∀ x, D.Ymap Q α k (0,x) = x ∧ HasDerivAt (fun s => D.Ymap Q α k (s,x)) 0 0) ∧
    (∀ z ∈ e.target, D.WaveAt Q α k z) ∧
    (∀ z ∈ Einstein.NormalFlow.slab (2*a) (D.vacuumRegion k), D.WaveAt Q α k z) := by
  intro e
  have hs := D.chart_source Q ha hT α k
  exact ⟨hs,D.chart_smooth Q ha α k,D.chart_inverse_smooth Q ha α k,
    fun p hp => D.chart_apply Q ha α k p (hs.le hp),
    fun p hp => D.pull Q ha hT α k hG p (hs.le hp),
    fun p hp => D.harmonic Q ha hT hc α k hG p (hs.le hp),
    fun x => ⟨D.zero Q α k x,D.velocity Q α k x⟩,
    fun _ hz => D.target_wave Q ha hT hc α k hz,D.extension Q ha hT α k⟩

end Curvature.WaveAtlas.Assignments
