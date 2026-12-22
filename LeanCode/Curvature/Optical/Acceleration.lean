import Curvature.Optical.Acceleration.Bridge
import Curvature.Optical.Acceleration.Decomposition
import Curvature.Optical.BroadFace

/-!
# The spatial derivative of mixed acceleration

Lemma 72.13 (`st:fd096-1:acceleration-identity`). Use arbitrary screen
arguments rather than differentiating a frame on the face. The two
covariant derivatives act on the extension by projection in every
tensor slot. The generator is left unprojected in the second derivative.
The equality holds on the closed slab, including both caps.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea
open Chart (Form Lin)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E}
    {p : ℝ × M} {q : times a c × M}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "D" => ℝ × E
local notation "W" => cylinder a c E

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem acceleration_identity (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (o : Orientation ℝ D Slot) (u v : (d.screenIn hχ hp hx).plane) :
    let z := coords χ p
    d.gradOneIn χ (d.kappaBarIn χ) z u.val v.val =
      d.gradTwoIn χ (d.kPIn χ) z (d.LIn χ z) u.val v.val +
      d.kappaBarIn χ z u.val * d.kappaBarIn χ z v.val +
      d.kPIn χ z (d.chiSharpIn hχ hp hx u).val v.val -
      (1/2) * (d.alphaIn χ z u.val v.val +
        Contraction.curvatureMap (d.screenIn hχ hp hx) o (d.rhoIn χ z) (d.sigmaIn hχ hp hx o) u v) -
      d.dIn χ z * (d.chiIn χ z u.val v.val + d.kPIn χ z u.val v.val) := by
  have he := d.accelerationError_projected hχ hp hx u.val v.val
  dsimp only at he ⊢
  rw [d.projIn_eq hχ hp hx,d.projIn_eq hχ hp hx,Screen.proj_eq _ u.property,
    Screen.proj_eq _ v.property,accelerationError,d.mixed_timeIn hχ hp hx o u v] at he
  rw [d.kP_chiSharpIn hχ hp hx]
  exact sub_eq_zero.mp he

end Curvature.Optical.ClosedData

namespace Curvature.Optical.BroadFace.Chart

open ClosedData
open Sharp (X)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} (H : Chart s Λ E M) {χ : OpenPartialHomeomorph M E} {r : ℝ × X}

local notation "S" => 𝓘(ℝ,E)

theorem acceleration (hχ : χ ∈ maximalAtlas S ∞ M) (hr : r ∈ cylinder 0 s X)
    (hx : H.x r ∈ χ.source) (o : Orientation ℝ (ℝ × E) Slot) (x y : X) :
    let z := coords χ (H.Φ r)
    let e := H.transport.screenEquiv hχ (H.on_face hr) hx
    let u := e x
    let v := e y
    H.d.gradOneIn χ (H.d.kappaBarIn χ) z u.val v.val =
      H.d.gradTwoIn χ (H.d.kPIn χ) z (H.d.LIn χ z) u.val v.val +
      H.d.kappaBarIn χ z u.val * H.d.kappaBarIn χ z v.val +
      H.d.kPIn χ z (H.d.chiSharpIn hχ (H.mem hr) hx u).val v.val -
      (1/2) * (H.d.alphaIn χ z u.val v.val +
        Contraction.curvatureMap (H.d.screenIn hχ (H.mem hr) hx) o
          (H.d.rhoIn χ z) (H.d.sigmaIn hχ (H.mem hr) hx o) u v) -
      H.d.dIn χ z * (H.d.chiIn χ z u.val v.val + H.d.kPIn χ z u.val v.val) :=
  H.d.acceleration_identity hχ (H.mem hr) hx o
    (H.transport.screenEquiv hχ (H.on_face hr) hx x)
    (H.transport.screenEquiv hχ (H.on_face hr) hx y)

end Curvature.Optical.BroadFace.Chart
