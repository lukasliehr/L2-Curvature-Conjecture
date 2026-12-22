import Curvature.Optical.ParallelFrame.Broad
import Curvature.Optical.ParallelFrame.Orientation

/-!
# The oriented parallel frame of a broad face

Lemma 72.8 (`st:fd096-1:frame-evolution`). The canonical field
`H.frame` is a basis at each point, with the given four-volume
normalization. Uniqueness is on the physical strip, among all smooth
parallel pairs with the prescribed initial values. The equations
`Dt_Z`, `Dt_γ`, `metric_ode`, `frameMatrix_ode` and the bounds
`kStar_le`, `uniform` are proved in `ParallelFrame.Broad`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X)
open Sharp.Frame (basis)
open Sharp.Frame.SlabField (vector coordinate)
open ClosedData (cylinder)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M)

theorem frame_oriented {z : ℝ × X} (hz : z ∈ cylinder 0 s X) :
    H.d.volume H.o (H.Φ z) (H.mem hz) ![H.d.T (H.Φ z),H.d.V (H.Φ z),
      (0,H.Z z (H.frame z.1 z.2 0)),(0,H.Z z (H.frame z.1 z.2 1))] = 1 := by
  rw [← ParallelFrame.signed_eq H.transport H.o H.frame hz]
  refine ParallelFrame.oriented H.transport H.o (fun i => (H.frame_smooth i).continuousOn)
    (fun _ hq => H.frame_ortho hq) ?_ z hz
  intro y
  rw [ParallelFrame.signed_eq H.transport H.o H.frame (H.initial y),H.frame_zero]
  exact H.oriented y

theorem Dt_Z_pair {z : ℝ × X} (hz : z ∈ cylinder 0 s X) (i : Fin 2) (w : X) :
    (H.P z.1).g z.2 (Tensor.vectorEquiv X (H.Dt (coordinate i) z)) w =
      bilinear (H.K z) (basis i) w := by
  rw [H.Dt_Z hz,H.A_apply hz]

theorem existsUnique_parallel :
    ∃! F : ↥(cylinder 0 s X) → Fin 2 → X,
      ∃ V : Fin 2 → ℝ × X → X,
        (∀ i, ContDiffOn ℝ ∞ (V i) (cylinder 0 s X)) ∧
        (∀ y i, V i (0,y) = H.e y i) ∧
        (∀ z ∈ cylinder 0 s X, ∀ i, H.Dt (vector (V i)) z = 0) ∧
        ∀ z i, F z i = V i z.val := by
  refine ⟨fun z i => H.frame z.val.1 z.val.2 i,⟨fun i z => H.frame z.1 z.2 i,
    H.frame_smooth,fun y i => DFunLike.congr_fun (H.frame_zero y) i,
    fun _ hz => H.parallel hz,fun _ _ => rfl⟩,?_⟩
  rintro F ⟨V,hV,h₀,hD,hF⟩
  funext z i
  exact (hF z i).trans (H.frame_unique (hV i) (fun y => h₀ y i)
    (fun q hq => hD q hq i) z.property)

theorem frame_evolution (hK : 1 ≤ K₀) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s η h : ℝ} (H : BroadFace s η h K₀ Λ E M),
      (∀ y, H.kStar y ≤ Λ*h) ∧
      eLpNorm (fun z : ℝ × X => (H.P z.1).matrix z.2 - 1) ⊤ (Sharp.slab s) +
        eLpNorm (fun z => H.frameMatrix z - 1) ⊤ (Sharp.slab s) +
        eLpNorm (fun z => H.J z - 1) ⊤ (Sharp.slab s) ≤ ENNReal.ofReal (C * (h+η)) :=
  ⟨ParallelFrame.cost K₀ Λ,ParallelFrame.cost_pos hK hΛ,fun H => ⟨H.kStar_le,H.uniform⟩⟩

end Curvature.Optical.BroadFace
