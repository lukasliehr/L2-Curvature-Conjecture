import Curvature.WaveAtlas.Images.Charts
import Curvature.WaveAtlas.Local.Zero

/-!
# Forward and inverse wave labels

For `st:fd203-3:images`, translation is performed before
and after the normal flow. Both derivative arrays and both
displacements retain their original bounds. At time zero
the coordinate time vector has zero spatial velocity.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Assignments

open Harmonic (X)
open Einstein (point spacePart)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R H Λ M T J a t : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    (D : Assignments L E) (Q : PatchFamily P C T J) (ha : 0 < a) (hT : 2*a < T)
    (hc : Flow.c Λ*T ≤ r/32) (α : A) (k : D.Label)

theorem Ymap_smooth :
    ContDiffOn ℝ ∞ (D.Ymap Q α k) (Einstein.NormalFlow.box T univ) :=
  ((Q.patch α (D.patch k)).Y_smooth.comp
    (contDiffOn_fst.prodMk (contDiffOn_snd.add contDiffOn_const))
    (fun _ hx => ⟨hx.1,trivial⟩)).sub contDiffOn_const

theorem Xmap_smooth :
    ContDiffOn ℝ ∞ (D.Xmap Q α k) (Einstein.NormalFlow.box T univ) :=
  ((Q.patch α (D.patch k)).Xinv_smooth.comp
    (contDiffOn_fst.prodMk (contDiffOn_snd.add contDiffOn_const))
    (fun _ hx => ⟨hx.1,trivial⟩)).sub contDiffOn_const

theorem zero (x : X) : D.Ymap Q α k (0,x) = x := by
  rw [Ymap,(Q.patch α (D.patch k)).Y_zero,add_sub_cancel_right]

theorem velocity (x : X) : HasDerivAt (fun s => D.Ymap Q α k (s,x)) 0 0 := by
  let V := Q.patch α (D.patch k)
  have he : HasDerivAt (fun s => V.Y (s,x+D.center k)) 0 0 := by
    have hh := (V.Y_derivative V.flow_setting.zero (x+D.center k)).differentiableAt.hasDerivAt
    rwa [V.Y_velocity_zero] at hh
  exact he.sub_const _

variable (ht : t ∈ Ioo (-T) T)
include ht

theorem forward_inverse (x : X) :
    D.Ymap Q α k (t,D.Xmap Q α k (t,x)) = x := by
  simp only [Ymap,Xmap,sub_add_cancel,(Q.patch α (D.patch k)).Y_Xinv ht,add_sub_cancel_right]

theorem inverse_forward (x : X) :
    D.Xmap Q α k (t,D.Ymap Q α k (t,x)) = x := by
  simp only [Ymap,Xmap,sub_add_cancel,(Q.patch α (D.patch k)).Xinv_Y ht,add_sub_cancel_right]

theorem displacement (x : X) :
    ‖D.Ymap Q α k (t,x) - x‖ ≤ Flow.c Λ * |t| := by
  change ‖(Q.patch α (D.patch k)).Y (t,x+D.center k) - D.center k - x‖ ≤ _
  rw [sub_sub,add_comm (D.center k)]
  exact (Q.patch α (D.patch k)).Y_displacement ht _

theorem inverse_displacement (x : X) :
    ‖D.Xmap Q α k (t,x) - x‖ ≤ Flow.c Λ * |t| := by
  change ‖(Q.patch α (D.patch k)).Xinv (t,x+D.center k) - D.center k - x‖ ≤ _
  rw [sub_sub,add_comm (D.center k)]
  exact (Q.patch α (D.patch k)).Xinv_displacement ht _

theorem bounds (x : X) :
    ‖D.Ymap Q α k (t,x) - x‖ ≤ Flow.c Λ * |t| ∧
    ‖D.Xmap Q α k (t,x) - x‖ ≤ Flow.c Λ * |t| ∧
    ‖deriv (fun s => D.Ymap Q α k (s,x)) t‖ ≤ Flow.c Λ ∧
    ‖deriv (fun s => D.Xmap Q α k (s,x)) t‖ ≤ Flow.E Λ T J * Flow.c Λ ∧
    ‖fderiv ℝ (fun y => D.Ymap Q α k (t,y)) x‖ ≤ Flow.E Λ T J ∧
    ‖fderiv ℝ (fun y => D.Xmap Q α k (t,y)) x‖ ≤ Flow.E Λ T J := by
  refine ⟨D.displacement Q α k ht x,D.inverse_displacement Q α k ht x,?_⟩
  let V := Q.patch α (D.patch k)
  simp only [Ymap,Xmap,deriv_sub_const,fderiv_sub_const]
  rw [fderiv_comp_add_right (f := fun y => V.Y (t,y)),
    fderiv_comp_add_right (f := fun y => V.Xinv (t,y))]
  exact (V.bounds ht (x+D.center k)).2.2

end Curvature.WaveAtlas.Assignments
