import Curvature.Graph.SpatialFlow.Equations

/-!
# The spatial chain rule and the spacetime rows

These identities are on the open flow strip, so they remain valid
as germs on the closed strip. They give the spacetime Hessian in
the actual wave coordinates. See `st:fd030-3:coefficients`.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.SpatialFlow

open Harmonic (X)
open WaveAtlas (Layout)
open WaveAtlas.Construction (Plan Output)
open Einstein (point spacetime)
open FirstJets (U)
open Einstein.CanonicalData (sliceIn)
open Einstein (Sym)

theorem point_derivative (t : ℝ) (x : X) :
    HasFDerivAt (point t) sliceIn x :=
  spacetime.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

private theorem time_column (y : X) :
    HasFDerivAt (point 1) sliceIn y := point_derivative _ _

local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R₀ Λ M : ℝ} {N : ℕ} {L : Layout Y r R₀ N}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i : Strip.Index Z) {t : ℝ}

local notation "J" => Ioo (-Z.c.T) Z.c.T
local notation "D" => Einstein.NormalFlow.box Z.c.T univ

theorem spatial_second (ht : t ∈ J) (x v w : X) :
    fderiv ℝ (fderiv ℝ (Strip.path O α i)) (t,x) (0,v) (0,w) =
      point 0 (FirstJets.P O α i (t,x) (R O α i (t,x) v w)) := by
  rw [PR O α i ht,← dx_mixed isOpen_Ioo (Strip.path_smooth O α i) ht]
  have hh : (t,x) ∈ D := ⟨ht,trivial⟩
  have hd := ((dx_smooth (open_box _) (Strip.path_smooth O α i)).contDiffAt
    ((open_box _).mem_nhds hh)).differentiableAt (by simp)
  have he : (fun y => dx (Strip.path O α i) (t,y) w) =
      sliceIn ∘ (fun y => FirstJets.P O α i (t,y) w) := by
    funext y
    have hy : (t,y) ∈ D := ⟨ht,trivial⟩
    rw [dx_eq (((Strip.path_smooth O α i).contDiffAt
      ((open_box _).mem_nhds hy)).differentiableAt (by simp)),FirstJets.space_eq O α i ht]
    rfl
  have ha := hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have hb := ((spatial_slice (FirstJets.P_smooth O α i) ht).differentiable
    (by simp) x).hasFDerivAt
  have h₁ := (Chart.hasFDerivAt_eval ha w).fderiv
  have h₂ := (sliceIn.hasFDerivAt.comp x (Chart.hasFDerivAt_eval hb w)).fderiv
  simp only [Function.comp_apply] at h₁
  rw [he] at h₁
  exact DFunLike.congr_fun (h₁.symm.trans h₂) v

theorem mixed_second (ht : t ∈ J) (x : X) (v : Param) :
    let G := Strip.matrix O α i
    let z := Strip.path O α i (t,x)
    fderiv ℝ (fderiv ℝ (Strip.path O α i)) (t,x) (1,0) v =
      point 0 (fderiv ℝ U (G z) (fderiv ℝ G z (fderiv ℝ (Strip.path O α i) (t,x) v))) := by
  intro G z
  rw [mixed isOpen_Ioo (Strip.path_smooth O α i) ht]
  have hh : (t,x) ∈ D := ⟨ht,trivial⟩
  have hd := ((Strip.path_smooth O α i).contDiffAt
    ((open_box _).mem_nhds hh)).differentiableAt (by simp)
  have hg := ((matrix_smooth O α i).contDiffAt ((Einstein.Iteration.isOpen_openSlab _).mem_nhds
    (FirstJets.path_mem_open O α i ht x))).differentiableAt (by simp)
  have hu := (FirstJets.U_smooth.contDiffAt
    (Einstein.isOpen_admissible.mem_nhds (data_mem O α i ht x).1)).differentiableAt (by simp)
  have he : (fun z : Param => deriv (fun s => Strip.path O α i (s,z.2)) z.1) =ᶠ[𝓝 (t,x)]
      point 1 ∘ U ∘ G ∘ Strip.path O α i :=
    ((open_box _).eventually_mem hh).mono fun _ hz => (path_time O α i hz.1 _).deriv
  rw [he.fderiv_eq (𝕜 := ℝ)]
  exact DFunLike.congr_fun ((time_column _).comp (t,x)
    (hu.hasFDerivAt.comp (t,x) (hg.hasFDerivAt.comp (t,x) hd.hasFDerivAt))).fderiv v

end Curvature.Graph.SpatialFlow
