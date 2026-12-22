import Curvature.Optical.ParallelFrame.Transport
import Curvature.Optical.BroadFace

/-!
# Evolution of the prescribed initial frame on a broad face

Lemma 72.8 (`st:fd096-1:frame-evolution`). All fields here come from
the one face. The matrix and metric equations use its induced time
connection, and the constants are fixed by the two input bounds.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X)
open Sharp.Frame (Basis₂ basis)
open Sharp.Frame.SlabField (vector coordinate)
open Heat.Plane (Mat)
open ParallelFrame (Evolution strip)
open ClosedData (cylinder)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M)

theorem exists_frame : ∃ e, Evolution s H.P H.A H.e e :=
  H.transport.plane_evolution (Q := H.P) (fun z hz => H.P_g hz.1 z.2) H.smooth H.ortho

def frame : ℝ → X → Basis₂ := H.exists_frame.choose

theorem evolution : Evolution s H.P H.A H.e H.frame := H.exists_frame.choose_spec

theorem frame_smooth (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => H.frame z.1 z.2 i) (cylinder 0 s X) :=
  H.evolution.smooth i

theorem frame_extension (i : Fin 2) :
    ∃ V : ℝ × X → X, ContDiff ℝ ∞ V ∧
      EqOn V (fun z => H.frame z.1 z.2 i) (cylinder 0 s X) :=
  H.evolution.extension (fun _ hz => H.transport.smooth_A (H.on_face hz)) H.smooth i

theorem frame_zero (y : X) : H.frame 0 y = H.e y := H.evolution.initial y

theorem frame_ortho {z : ℝ × X} (hz : z ∈ cylinder 0 s X) (i j : Fin 2) :
    H.γ z (H.frame z.1 z.2 i) (H.frame z.1 z.2 j) = if i = j then 1 else 0 := by
  rw [← H.P_g hz.1 z.2]
  exact H.evolution.ortho z.1 hz.1 z.2 i j

theorem parallel {z : ℝ × X} (hz : z ∈ cylinder 0 s X) (i : Fin 2) :
    H.Dt (vector (fun q => H.frame q.1 q.2 i)) z = 0 :=
  H.evolution.dt_zero hz.1 _ i

theorem frame_unique {u : ℝ × X → X} {i : Fin 2}
    (hu : ContDiffOn ℝ ∞ u (cylinder 0 s X)) (hi : ∀ y, u (0,y) = H.e y i)
    (hd : ∀ z ∈ cylinder 0 s X, H.Dt (vector u) z = 0) :
    EqOn u (fun z => H.frame z.1 z.2 i) (cylinder 0 s X) :=
  H.evolution.unique_dt hu hi hd

theorem Dt_Z {z : ℝ × X} (hz : z ∈ cylinder 0 s X) (i : Fin 2) :
    Tensor.vectorEquiv X (H.Dt (coordinate i) z) = H.A z (basis i) :=
  H.transport.Dt_coordinate hz i

theorem Dt_γ {z : ℝ × X} (hz : z ∈ cylinder 0 s X) :
    H.Dt (fun y => Tensor.ofBilinear (H.γ y).toBilinForm) z = 0 :=
  H.transport.Dt_γ hz

def frameMatrix : ℝ × X → Mat := ParallelFrame.matrix H.frame

theorem frameMatrix_zero (y : X) : H.frameMatrix (0,y) = H.initialMatrix y := by
  unfold frameMatrix ParallelFrame.matrix
  rw [H.frame_zero]
  rfl

theorem frameMatrix_ode {t : ℝ} (ht : t ∈ Icc 0 s) (y : X) :
    HasDerivWithinAt (fun r => H.frameMatrix (r,y))
      (-(Tensor.frameMatrix basis (H.A (t,y)) * H.frameMatrix (t,y))) (Icc 0 s) t :=
  H.evolution.matrix_ode ht y

theorem metric_ode {t : ℝ} (ht : t ∈ Icc 0 s) (y : X) :
    HasDerivWithinAt (fun r => (H.P r).matrix y)
      ((2:ℝ) • ParallelFrame.entries H.K (t,y)) (Icc 0 s) t :=
  ParallelFrame.metric_derivative (P := H.P) (K := H.K)
    (fun r hr x => H.metric_derivative (z := (r,x)) (ClosedData.mem hr)) ht y

def kStar (y : X) := ∫ t, H.length H.K (t,y) ∂Sharp.time s

theorem kStar_le (y : X) : H.kStar y ≤ Λ*h :=
  H.transport.plane_kStar (Q := H.P) (e₀ := H.e)
    (fun z hz => H.P_g hz.1 z.2) H.evolution H.time.2 H.ray_size.1
    (fun z hz => (H.lapse z hz).2) H.ray y

theorem uniform :
    eLpNorm (fun z : ℝ × X => (H.P z.1).matrix z.2 - 1) ⊤ (Sharp.slab s) +
    eLpNorm (fun z => H.frameMatrix z - 1) ⊤ (Sharp.slab s) +
    eLpNorm (fun z => H.J z - 1) ⊤ (Sharp.slab s) ≤
      ENNReal.ofReal (ParallelFrame.cost K₀ Λ * (h+η)) :=
  H.evolution.uniform (K := H.K) H.sectionData.smooth.continuousOn
    (fun _ hz => H.A_apply hz) (fun r hr y => H.metric_derivative (z := (r,y)) (ClosedData.mem hr))
    H.one_le_K₀ H.ray_size.1 H.size.1.le H.kStar_le H.metric_initial H.frame_initial

end Curvature.Optical.BroadFace
