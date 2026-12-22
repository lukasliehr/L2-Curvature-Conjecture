import Curvature.Optical.Potential.Geometry
import Curvature.Optical.Potential.Frame

/-!
# Entries in the prescribed parallel frame

Each component is a real function on the chart. The definitions of
the two curvature entries and the projected section derivative use
a positive product chart at the given point. The geometric remainder
can be written using only ordinary scalar functions in the frame.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Potential

open NormalFoliation OrientedVolume Atlas ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂)
open Bel.Null (Index)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} {H : BroadFace.Chart s Λ E M}
    {χ : OpenPartialHomeomorph M E} {z : Base}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => cylinder 0 s X
local notation "W" => cylinder 0 s E

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

structure Coordinates (H : BroadFace.Chart s Λ E M) (z : Base) where
  chart : OpenPartialHomeomorph M E
  atlas : chart ∈ maximalAtlas 𝓘(ℝ,E) ∞ M
  mem : H.x z ∈ chart.source
  positive : Positive H z atlas mem

def coordinates (H : BroadFace.Chart s Λ E M) (hz : z ∈ D) : Coordinates H z :=
  Classical.choice (by
    obtain ⟨ρ,hρ,hx,ho⟩ := positive_chart H hz
    exact ⟨⟨ρ,hρ,hx,ho⟩⟩)

def curvatureAt (C : Coordinates H z) (hz : z ∈ D) : X :=
  H.n z • WithLp.toLp 2 ![H.d.rhoIn C.chart (H.transport.ΦIn C.chart z),
    H.d.sigmaIn C.atlas (H.mem hz) C.mem (timeFirst H.o.basis).orientation]

open scoped Classical in
def curvature (H : BroadFace.Chart s Λ E M) (z : Base) : X :=
  if hz : z ∈ D then curvatureAt (coordinates H hz) hz else 0

theorem curvature_eq (H : BroadFace.Chart s Λ E M) (hz : z ∈ D) :
    curvature H z = curvatureAt (coordinates H hz) hz := dif_pos hz

namespace Frame
variable (f : Frame H)

def K (i j : Index) (z : Base) := bilinear (H.kP z) (f.e z.1 z.2 i) (f.e z.1 z.2 j)
def B (i j : Index) (z : Base) := bilinear (H.χ z) (f.e z.1 z.2 i) (f.e z.1 z.2 j)
def F (i : Index) (z : Base) := oneFormEquiv X (H.kappaBar z) (f.e z.1 z.2 i)
def dn (i : Index) (z : Base) := fderiv ℝ (fun y => H.n (z.1,y)) z.2 (f.e z.1 z.2 i)

def spatialAt (C : Coordinates H z) (i j : Index) :=
  H.d.gradOneIn C.chart (H.d.ambient.lapseIn C.chart • H.d.kappaBarIn C.chart)
    (H.transport.ΦIn C.chart z) (H.columnIn f.e C.chart i z) (H.columnIn f.e C.chart j z)

open scoped Classical in
def spatial (i j : Index) (z : Base) :=
  if hz : z ∈ D then f.spatialAt (coordinates H hz) i j else 0

def lower (i j : Index) (z : Base) : ℝ :=
  f.dn i z * f.F j z + H.n z *
    (f.F i z * f.F j z + (∑ l, f.B i l z * f.K l j z) -
      H.d.defect (H.Φ z) * (f.B i j z + f.K i j z) +
      (1/2) * (∑ l, f.B i l z * f.B l j z) +
      (1/2) * H.d.defect (H.Φ z) * f.B i j z)

def P (w : Base → X) (i j : Index) := primitive i j (f.K i j) (f.B i j) w

def G (r : Base → X) (i j : Index) := remainder i j (f.lower i j) r

theorem curvatureAt_component (C : Coordinates H z) (hz : z ∈ D) (i j : Index) :
    let w := H.transport.ΦIn C.chart z
    let T := H.d.screenIn C.atlas (H.mem hz) C.mem
    let o := (timeFirst H.o.basis).orientation
    let e := f.basisIn C.atlas hz C.mem
    component i j (curvatureAt C hz) =
      H.n z * Contraction.curvatureMap T o (H.d.rhoIn C.chart w)
        (H.d.sigmaIn C.atlas (H.mem hz) C.mem o) (e i) (e j) := by
  dsimp only
  rw [curvatureAt,map_smul,smul_eq_mul]
  exact congrArg (H.n z * ·) (f.constant_component C.atlas hz C.mem C.positive i j _).symm

theorem spatialAt_apply (C : Coordinates H z) (hz : z ∈ D) (i j : Index) :
    f.spatialAt C i j = f.dn i z * f.F j z +
      H.n z * H.d.gradOneIn C.chart (H.d.kappaBarIn C.chart)
        (H.transport.ΦIn C.chart z) (H.columnIn f.e C.chart i z) (H.columnIn f.e C.chart j z) := by
  have hw := H.transport.maps C.chart hz
  have hn := ((H.d.lapse_ext C.chart C.atlas _ (H.mem hz).1 C.mem).regular hw).differentiableWithinAt
    (by simp)
  have hF := ((H.d.kappaBarIn_ext C.atlas (H.mem hz) C.mem).regular hw).differentiableWithinAt
    (by simp)
  have hl : H.d.ambient.lapseIn C.chart (H.transport.ΦIn C.chart z) = H.n z :=
    H.d.lapseIn_eq (p := H.Φ z) C.mem
  rw [spatialAt,gradOneIn,gradOneIn,dn,F,H.dn_chart C.atlas hz C.mem,
    H.kappaBar_chart C.atlas hz C.mem,fderivWithin_smul (unique H.d.lt _ hw) hn hF]
  simp only [Pi.smul_apply',add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,hl,
    smul_eq_mul,BroadFace.Chart.columnIn]
  ring

end Frame
end Curvature.Optical.Potential
