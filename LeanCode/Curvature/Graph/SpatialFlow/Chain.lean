import Curvature.Graph.SpatialFlow.Coefficients
import Curvature.Graph.SpatialFlow.Rows

/-!
# Linear and bilinear expressions for the flow derivatives

These identities are on the open flow strip, so they remain valid
as germs on the closed strip. They give both parts of the metric
chain rule in the actual wave coordinates. See `st:fd030-3:coefficients`.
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

local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R₀ Λ M : ℝ} {N : ℕ} {L : Layout Y r R₀ N}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i : Strip.Index Z) {t : ℝ}

local notation "J" => Ioo (-Z.c.T) Z.c.T
local notation "D" => Einstein.NormalFlow.box Z.c.T univ

theorem P_time_coeff (ht : t ∈ J) (x : X) :
    deriv (fun s => FirstJets.P O α i (s,x)) t =
      Plinear (data O α i (t,x)) (fderiv ℝ (Strip.matrix O α i) (Strip.path O α i (t,x))) := by
  let y := Strip.spatial O α i (t,x)
  have hg := ((matrix_smooth O α i).contDiffAt ((Einstein.Iteration.isOpen_openSlab _).mem_nhds
    (point_mem ht y))).differentiableAt (by simp)
  have hu := (FirstJets.U_smooth.contDiffAt
    (Einstein.isOpen_admissible.mem_nhds (admissible O α i ht y))).differentiableAt (by simp)
  have he := hu.hasFDerivAt.comp y (hg.hasFDerivAt.comp y (point_derivative t y))
  rw [P_time O α i ht]
  change (fderiv ℝ (U ∘ (Strip.matrix O α i ∘ point t)) y).comp _ = _
  rw [he.fderiv]
  rfl

theorem Ustar_second (ht : t ∈ J) (y v w : X) :
    let G := Strip.matrix O α i
    let z := point t y
    fderiv ℝ (fderiv ℝ (Ustar O α i t)) y v w =
      fderiv ℝ U (G z) (fderiv ℝ (fderiv ℝ G) z (point 0 v) (point 0 w)) +
      fderiv ℝ (fderiv ℝ U) (G z) (fderiv ℝ G z (point 0 v))
        (fderiv ℝ G z (point 0 w)) := by
  intro G z
  let F := G ∘ point t
  let D₁ (x : X) := (fderiv ℝ G (point t x)).comp sliceIn
  have hm (x) := (matrix_smooth O α i).contDiffAt
    ((Einstein.Iteration.isOpen_openSlab _).mem_nhds (point_mem ht x))
  have hg (x) : HasFDerivAt F (D₁ x) x :=
    ((hm x).differentiableAt (by simp)).hasFDerivAt.comp x (point_derivative t x)
  have hu (x) := FirstJets.U_smooth.contDiffAt
    (Einstein.isOpen_admissible.mem_nhds (admissible O α i ht x))
  have he : fderiv ℝ (Ustar O α i t) = fun x => (fderiv ℝ U (F x)).comp (D₁ x) :=
    funext fun x => (((hu x).differentiableAt (by simp)).hasFDerivAt.comp x (hg x)).fderiv
  let L := (ContinuousLinearMap.compL ℝ X Einstein.X (Sym 4)).flip sliceIn
  have hd := HasFDerivAt.comp (F := DG) (G := X →L[ℝ] Sym 4) (g := L) (g' := L) y
    L.hasFDerivAt
    ((((hm y).fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiableAt
      (by simp)).hasFDerivAt.comp y (point_derivative t y))
  have hc := (((hu y).fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiableAt
    (by simp)).hasFDerivAt.comp y (hg y)
  rw [he]
  have hh := DFunLike.congr_fun (hc.clm_comp hd).fderiv v
  exact DFunLike.congr_fun hh w

theorem R_time_coeff (ht : t ∈ J) (x : X) :
    let z := Strip.path O α i (t,x)
    let G := Strip.matrix O α i
    let c := data O α i (t,x)
    deriv (fun s => R O α i (s,x)) t =
      Rlinear c (fderiv ℝ (fderiv ℝ G) z) +
      Rquadratic c (fderiv ℝ G z) (fderiv ℝ G z) := by
  intro z G c
  ext v w
  rw [R_time O α i ht,Ustar_second O α i ht,map_add,add_apply,add_apply]
  rfl

end Curvature.Graph.SpatialFlow
