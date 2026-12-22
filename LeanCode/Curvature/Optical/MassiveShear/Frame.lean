import Curvature.Optical.MassiveShear.Face
import Curvature.Optical.MassiveShear.Fields

/-!
# The parallel frame of a prepared face

For `st:a19-massive-shear:setting`. The parallel frame of a face is an orthonormal pair of the
screen at every point, the caps included. The components of a covariant screen tensor in this
frame form a list whose Euclidean norm is the fibre norm of the tensor.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Face

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space ChartPlane)
open PhaseSlab (metric_slice)
open Sharp (X)
open Sharp.Frame (ListSpace Word)

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ) {z : ℝ × X}
    (hz : z ∈ ClosedData.cylinder 0 S X)
include hz

/-- The chart takes values in the level of the phase. -/
theorem level : G.phase.phase θ (F.Φ z) = v := (F.bijective.mapsTo hz).2

/-- At a fixed time the chart is differentiable. -/
theorem slice_diff : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,Space) (fun y => F.x (z.1,y)) z.2 := by
  by_contra h
  have hi := F.P.immersion z ⟨hz,mem_univ _⟩
  rw [mfderiv_zero_of_not_mdifferentiableAt h] at hi
  exact zero_ne_one (congrArg (fun w : X => w 0) (hi (a₁ := (0 : X))
    (a₂ := (WithLp.toLp 2 fun _ => 1 : X)) rfl))

/-- The derivatives of the chart in the parameters `y` are tangent to the section. -/
theorem level_zero (w : X) : G.phase.dslice (F.Φ z) θ (F.setting.Z z w) = 0 := by
  have hc : (fun y => G.phase.u (z.1,F.x (z.1,y),θ)) = fun _ => v :=
    funext fun y => F.level (z := (z.1,y)) (ClosedData.mem (p := (z.1,y)) hz.1)
  have hu : MDifferentiableAt 𝓘(ℝ,Space) 𝓘(ℝ,ℝ) (fun x => G.phase.u (z.1,x,θ)) (F.x z) := by
    by_contra h
    refine PhaseSlab.dx_ne_zero G.phase (p := F.Φ z) hz.1 (mem_univ θ) ?_
    exact congrArg (fun L : Space →L[ℝ] ℝ => L) (mfderiv_zero_of_not_mdifferentiableAt h)
  have hd := mfderiv_comp_apply z.2 (g := fun x => G.phase.u (z.1,x,θ)) hu (F.slice_diff hz) w
  have he : mfderiv 𝓘(ℝ,X) 𝓘(ℝ,ℝ) (fun y => G.phase.u (z.1,F.x (z.1,y),θ)) z.2 = 0 := by
    rw [hc]
    exact mfderiv_const
  exact hd.symm.trans (DFunLike.congr_fun he w)

/-- The parallel frame is an orthonormal pair of the screen at every point of the face. -/
theorem screenPair : G.phase.ScreenPair (F.Φ z) θ (F.E z) where
  mem i := (PositivePhase.plane_iff (p := F.Φ z) hz.1 (mem_univ θ)).mpr ⟨rfl,F.level_zero hz _⟩
  pair i j := by
    refine Eq.trans ?_ (F.parallel.ortho z.1 hz.1 z.2 i j)
    rw [metric_slice]
    simp only [E,mul_zero,zero_add]
    rfl

omit hz in
/-- The components of a covariant tensor field in the parallel frame of the face. -/
def comp {r : ℕ} (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) (z : ℝ × X) : ListSpace r :=
  WithLp.toLp 2 fun w => T (F.Φ z) fun i => F.E z (w i)

omit hz in
theorem comp_apply {r : ℕ} (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) (z : ℝ × X) (w : Word r) :
    F.comp T z w = T (F.Φ z) fun i => F.E z (w i) := rfl

/-- The Euclidean norm of the component list is the fibre norm. -/
theorem norm_comp {r : ℕ} (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) :
    ‖F.comp T z‖ = G.phase.size (F.Φ z) θ (T (F.Φ z)) := by
  rw [(F.screenPair hz).size (p := F.Φ z) hz.1 (mem_univ θ)]
  rfl

end Curvature.Optical.MassiveShear.Face
