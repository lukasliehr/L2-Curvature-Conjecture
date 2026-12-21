import Curvature.Einstein.Cap.Normal.Jet

/-!
# Matching the first jets of normal charts

Step 1 of `st:einstein-b:cap-matching:same-side`. The two sides can
use different metric representatives and different open domains. At
each common face point both the values and the full first derivatives
are determined by the two forms on the single label manifold.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)

variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold S ∞ N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}

def Normal.ChartData.toNormal {A : Face N M ε} {p : N} (c : Normal.ChartData A p) :
    Normal A p where
  Z := c.Z
  G := c.G
  zero := c.zero
  center := c.center
  smooth := c.smooth
  inverse := c.inverse
  side := c.side
  strict := c.strict
  target := c.target
  labels := c.labels
  label_source := c.label_source
  face := fun _ _ ht => c.face ht
  normal := fun _ hx => c.normal hx
  pull := fun _ hx => c.pull hx
  G_smooth := c.smooth_G
  regular := c.units
  vacuum := fun _ hx ht => c.vacuum hx ht.le
  time := fun _ hx => c.time hx
  cross := fun _ hx => c.cross hx
  space := fun _ hx => c.space hx
  tangential := fun _ hx => c.tangential hx
  dt_time := fun _ hx => c.dt_time hx
  dt_cross := fun _ hx => c.dt_cross hx
  dt_space := fun _ hx => c.dt_space hx

def Face.normalChart (A : Face N M ε) (p : N) : Normal A p :=
  (Classical.choice (Normal.chart_exists A p)).toNormal

theorem Face.normalChart_lorentzian (A : Face N M ε) (p : N) {x : X}
    (hx : x ∈ (A.normalChart p).Z.source) :
    ∃ b : Basis (Fin 4) ℝ X, Observer.LorentzFrame (Einstein.metric (A.normalChart p).G x).toBilinForm b 0 :=
  (Classical.choice (Normal.chart_exists A p)).lorentzian hx

theorem Compatible.normalJets {A : Face N M ε} {B : Face N P ε} (h : Compatible A B) (p : N) :
    let a := A.normalChart p
    let b := B.normalChart p
    ∀ x ∈ a.Z.source ∩ b.Z.source, x 0 = 0 →
      a.G x = b.G x ∧ jet a.G x = jet b.G x :=
  fun _ hx => h.firstJet _ _ hx.1 hx.2

omit [IsManifold S ∞ N] in
theorem Compatible.firstDerivative {A : Face N M ε} {B : Face N P ε} {p : N}
    (h : Compatible A B) (a : Normal A p) (b : Normal B p) {x : X}
    (ha : x ∈ a.Z.source) (hb : x ∈ b.Z.source) (ht : x 0 = 0) :
    fderiv ℝ a.G x = fderiv ℝ b.G x :=
  Registration.Gauge.axis_ext fun i => congrFun (h.firstJet a b ha hb ht).2 i

end Curvature.Einstein.Cap
