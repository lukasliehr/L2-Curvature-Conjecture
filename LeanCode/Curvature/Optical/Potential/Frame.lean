import Curvature.Optical.Potential.Distribution
import Curvature.Optical.Potential.Geometry.Smooth
import Curvature.Optical.ParallelFrame
import Curvature.Optical.Contraction

/-!
# Constant components of the curvature map

In the given oriented orthonormal pair the same two linear functionals
apply to the potential, its error and the actual curvature. The spatial
parameter coordinates themselves may have either orientation.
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

structure Frame (H : BroadFace.Chart s Λ E M) where
  e : ℝ → X → Basis₂
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z : Base => e z.1 z.2 i) (cylinder 0 s X)
  parallel : ∀ z ∈ cylinder 0 s X, ∀ i, H.Dt (Sharp.Frame.SlabField.vector
    (fun y => e y.1 y.2 i)) z = 0
  ortho : ∀ z ∈ cylinder 0 s X, ∀ i j,
    H.γ z (e z.1 z.2 i) (e z.1 z.2 j) = if i = j then 1 else 0
  oriented : ∀ z : Base, ∀ hz : z ∈ cylinder 0 s X, H.d.volume H.o (H.Φ z) (H.mem hz)
    ![H.d.T (H.Φ z),H.d.V (H.Φ z),(0,H.Z z (e z.1 z.2 0)),(0,H.Z z (e z.1 z.2 1))] = 1

def parallelFrame {η h K₀ : ℝ} (B : BroadFace s η h K₀ Λ E M) : Frame B.toChart :=
  ⟨B.frame,B.frame_smooth,fun _ hz => B.parallel hz,fun _ hz => B.frame_ortho hz,
    fun _ hz => B.frame_oriented hz⟩

def Positive (H : BroadFace.Chart s Λ E M) (z : Base) (hχ : χ ∈ maximalAtlas S ∞ M)
    (hx : H.x z ∈ χ.source) : Prop :=
  (timeFirst (coordinateBasis hχ hx H.o.basis)).orientation = H.o.fibre (H.Φ z)

theorem positive_chart (H : BroadFace.Chart s Λ E M) (hz : z ∈ D) :
    ∃ (χ : OpenPartialHomeomorph M E) (hχ : χ ∈ maximalAtlas S ∞ M)
      (hx : H.x z ∈ χ.source), Positive H z hχ hx := by
  obtain ⟨χ,hχ,h⟩ := H.o.local_positive _ (H.mem hz)
  exact ⟨χ,hχ,h.self_of_nhdsWithin (H.mem hz)⟩

namespace Frame

variable (f : Frame H)

def basisIn (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D) (hx : H.x z ∈ χ.source) :
    Basis Index ℝ (H.d.screenIn hχ (H.mem hz) hx).plane :=
  (f.e z.1 z.2).map (H.transport.screenEquiv hχ (H.on_face hz) hx)

theorem basisIn_apply (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (i : Index) :
    (f.basisIn hχ hz hx i).val = H.columnIn f.e χ i z := rfl

theorem basisIn_ortho (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) :
    Observer.OrthoFrame (H.d.screenIn hχ (H.mem hz) hx).gamma (f.basisIn hχ hz hx) := by
  intro i j
  exact (H.transport.metric_pair hχ (H.on_face hz) hx (f.e z.1 z.2 i)
    (f.e z.1 z.2 j)).trans (f.ortho _ hz i j)

theorem basisIn_volume (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (ho : Positive H z hχ hx) :
    let P := H.d.screenIn hχ (H.mem hz) hx
    Bel.volume P.flat (timeFirst H.o.basis).orientation
      ![P.T,P.N,(f.basisIn hχ hz hx 0).val,(f.basisIn hχ hz hx 1).val] = 1 := by
  let b := timeFirst H.o.basis
  have he : LinearMap.BilinForm.toMatrix b (H.d.flatIn hχ (H.mem hz) hx).toLinearMap =
      Matrix.of fun i j => H.d.metricIn χ (H.transport.ΦIn χ z) (b i) (b j) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,Matrix.of_apply]
    rfl
  have h := f.oriented z hz
  rw [H.d.volume_chart H.o hχ (H.mem hz) hx ho] at h
  dsimp only
  rw [Bel.volume_eq _ (rfl : b.orientation = b.orientation),Bel.volumeIn,
    AlternatingMap.smul_apply,smul_eq_mul,basisIn_apply,basisIn_apply,
    BroadFace.Chart.columnIn,BroadFace.Chart.columnIn,
    H.transport.ZIn_apply hχ (H.on_face hz) hx,H.transport.ZIn_apply hχ (H.on_face hz) hx]
  change Real.sqrt |(LinearMap.BilinForm.toMatrix b
    (H.d.flatIn hχ (H.mem hz) hx).toLinearMap).det| * _ = 1
  rw [he]
  exact h

theorem constant_component (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (ho : Positive H z hχ hx) (i j : Index) (v : X) :
    Contraction.curvatureMap (H.d.screenIn hχ (H.mem hz) hx) (timeFirst H.o.basis).orientation
      (v 0) (v 1) (f.basisIn hχ hz hx i) (f.basisIn hχ hz hx j) = component i j v := by
  have hs := H.d.screenIn_valid hχ (H.mem hz) hx
  have he := f.basisIn_ortho hχ hz hx
  obtain ⟨b,hb,ht,hn,ha⟩ := Contraction.adapted hs he H.d.interior.dimension_four
  have hb' : b.orientation = (timeFirst H.o.basis).orientation := by
    apply ScreenAlgebra.orientation hb
    rw [ht,hn,ha,ha]
    exact f.basisIn_volume hχ hz hx ho
  have hj := ScreenAlgebra.epsilon_eq hb hb' i j
  rw [ScreenAlgebra.epsilon,ht,hn,ha,ha] at hj
  rw [Contraction.curvatureMap_apply,hj,he,component_apply]
  rfl

end Frame
end Curvature.Optical.Potential
