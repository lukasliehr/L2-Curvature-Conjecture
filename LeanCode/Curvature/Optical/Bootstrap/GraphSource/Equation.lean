import Curvature.Optical.Bootstrap.GraphSource.Differential
import Curvature.Optical.Bootstrap.GraphSource.Orientation
import Curvature.Optical.Bootstrap.GraphSource.Rows

/-!
# The Bianchi equation in the positive parallel frame

Read the two scalar gradients and all four lower order terms of
`st:fd113-1:graph-source` in the same frame and orientation. The lapse
converts the outgoing direction into the velocity of the chart.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open ClosedData NormalFoliation
open Sharp (X Cutoff)
open Angular (Space)
open Tensor (oneFormEquiv)
open Heat (Profiles)
open CutTrace (sigma)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent} (ht : z.1 ∈ Ioo 0 s)

local notation "f" => A.setting.d.interior
local notation "q" => A.setting.point z ht
local notation "o" => A.setting.d.interiorOrientation A.setting.o
local notation "l" => A.setting.openLift z ht
local notation "e" => A.setting.e (Prod.fst z) (Prod.snd z)
local notation "B₀" => finBasis ℝ (ℝ × Space)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem rho_slot (i : Fin 2) :
    oneFormEquiv _ ((f).screen.dP (f).rho q) (l (e i)).val = partialSlot A A.setting.ρ i z :=
  A.setting.dP_interior ht (f).smooth_rho (g := A.setting.ρ)
    (fun y => A.setting.rho_interior (z := (z.1,y)) ht) (e i)

theorem sigma_slot (i : Fin 2) :
    oneFormEquiv _ ((f).screen.dP ((f).sigmaField o) q) (l (e i)).val =
      partialSlot A (sigma A.setting) i z :=
  A.setting.dP_interior ht ((f).smooth_sigmaField o) (g := sigma A.setting)
    (fun y => A.setting.sigma_interior (z := (z.1,y)) ht) (e i)

theorem bianchi_entry (i : Fin 2) :
    A.setting.n z * oneFormEquiv _ ((f).screen.derivative B₀ (f).L (f).betaBar q)
      (l (e i)).val = transportEntry A i z := by
  rw [(f).bianchi_transport o B₀ (A.setting.point_domain ht)]
  simp only [map_add,map_neg,LinearMap.add_apply,LinearMap.neg_apply]
  rw [A.setting.star_interior ht, rho_slot A ht, sigma_slot A ht,
    bianchiError_eq A ht i o (A.setting.sigma_interior ht)
      (A.setting.star_interior ht (f).zetaBar i),transportEntry]
  simp only [add_sub_assoc,add_assoc]

end Curvature.Optical.Bootstrap.GraphSource
