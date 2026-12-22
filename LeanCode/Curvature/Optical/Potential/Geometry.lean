import Curvature.Optical.Potential.Geometry.Derivative
import Curvature.Optical.Potential.Geometry.Riccati

/-!
# Classical time derivatives in the parallel screen frame

Geometric part of `st:fd096-1:acceleration-potential`. The two
classical derivative formulas through the caps do not require a sign
choice for the frame. On the interior the Riccati equation separates
the outgoing curvature with its negative sign.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.BroadFace.Chart

open ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂)
open Sharp.Frame.SlabField (vector)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} (H : Chart s Λ E M) {χ : OpenPartialHomeomorph M E} {z : ℝ × X}
    (e : ℝ → X → Basis₂)
    (he : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X => e z.1 z.2 i) (cylinder 0 s X))
    (hpar : ∀ z ∈ cylinder 0 s X, ∀ i, H.Dt (vector (fun y => e y.1 y.2 i)) z = 0)

include he hpar

theorem chi_list_riccati (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (ht : z.1 ∈ Ioo 0 s) (hx : H.x z ∈ χ.source) (i j : Fin 2) :
    let hz : z ∈ cylinder 0 s X := ClosedData.mem (Ioo_subset_Icc_self ht)
    let w := H.transport.ΦIn χ z
    let B := H.transport.screenEquiv hχ (H.on_face hz) hx
    let u := B (e z.1 z.2 i)
    let v := B (e z.1 z.2 j)
    HasDerivAt (fun t => bilinear (H.χ (t,z.2)) (e t z.2 i) (e t z.2 j))
      (H.n z * (-H.d.alphaIn χ w u.val v.val -
        H.d.chiIn χ w (H.d.chiSharpIn hχ (H.mem hz) hx u).val v.val -
        H.d.dIn χ w * H.d.chiIn χ w u.val v.val)) z.1 := by
  intro hz w B u v
  have hh := (H.chi_list_derivative e he hpar hχ hz hx i j).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  exact hh.congr_deriv (congrArg (H.n z * ·) (H.d.riccati_chart hχ (H.mem hz) ht hx u v))

end Curvature.Optical.BroadFace.Chart
