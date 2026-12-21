import Curvature.Geometry.NormalProduct.ClockChart
import Curvature.Geometry.NormalProduct.Orbit

/-!
# A uniform neighbourhood for local normal orbits

In `st:main:normal-product` one open real time interval serves both
the initial and final times. The evaluation function is smooth on
a full open product before restricting either time to the allowed side.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

structure LocalFlow (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (J : Time.Domain) (t : M → ℝ) (p : M) where
  chart : ClockChart I J t p
  W : Set ℝ
  B : Set X
  open_W : IsOpen W
  open_B : IsOpen B
  mem_W : t p ∈ W
  mem_B : (chart.e p).2 ∈ B
  connected_W : W.OrdConnected
  flow : ℝ × ℝ × X → X
  smooth : ContDiffOn ℝ ∞ flow (W ×ˢ W ×ˢ B)
  start : ∀ s ∈ W, ∀ x ∈ B, flow (s,s,x) = x
  stays : ∀ r ∈ W ∩ J.carrier, ∀ s ∈ W, ∀ x ∈ B, (r,flow (r,s,x)) ∈ chart.e.target
  solves : ∀ s ∈ W, ∀ x ∈ B,
    Orbit I g t (W ∩ J.carrier) (fun r => chart.e.symm (r,flow (r,s,x)))

namespace LocalFlow

variable {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {p q : M} {r : ℝ} (L : LocalFlow I g J t p)

def interval := L.W ∩ J.carrier

def near := L.chart.e.source ∩ L.chart.e ⁻¹' (L.W ×ˢ L.B)

def curve (q : M) (r : ℝ) : M :=
  L.chart.e.symm (r,L.flow (r,t q,(L.chart.e q).2))

theorem open_near : IsOpen L.near :=
  L.chart.continuous.isOpen_inter_preimage L.chart.open_source (L.open_W.prod L.open_B)

theorem mem_near : p ∈ L.near :=
  ⟨L.chart.mem,by rw [L.chart.time _ L.chart.mem]; exact L.mem_W,L.mem_B⟩

theorem mem_interval (hq : q ∈ L.near) : t q ∈ L.interval := by
  rw [← L.chart.time _ hq.1]
  have h := L.chart.e.map_source hq.1
  rw [L.chart.target] at h
  exact ⟨hq.2.1,h.2.1⟩

theorem connected_interval : L.interval.OrdConnected := L.connected_W.inter J.connected

theorem eval_target (hq : q ∈ L.near) (hr : r ∈ L.interval) :
    (r,L.flow (r,t q,(L.chart.e q).2)) ∈ L.chart.e.target :=
  L.stays _ hr _ (L.mem_interval hq).1 _ hq.2.2

theorem curve_source (hq : q ∈ L.near) (hr : r ∈ L.interval) :
    L.curve q r ∈ L.chart.e.source :=
  L.chart.e.map_target (L.eval_target hq hr)

theorem curve_apply (hq : q ∈ L.near) (hr : r ∈ L.interval) :
    L.chart.e (L.curve q r) = (r,L.flow (r,t q,(L.chart.e q).2)) :=
  L.chart.e.right_inv (L.eval_target hq hr)

theorem initial (hq : q ∈ L.near) : L.curve q (t q) = q := by
  rw [curve,L.start _ (L.mem_interval hq).1 _ hq.2.2,← L.chart.time _ hq.1,Prod.mk.eta,
    L.chart.e.left_inv hq.1]

theorem orbit (hq : q ∈ L.near) : Orbit I g t L.interval (L.curve q) :=
  L.solves _ (L.mem_interval hq).1 _ hq.2.2

end LocalFlow
end Curvature.Temporal
