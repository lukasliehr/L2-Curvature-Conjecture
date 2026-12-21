import Curvature.WaveAtlas.Product.Setting

/-!
# Differential of the wave chart in product labels

The model change is the derivative of the original spatial chart
on the second factor and the identity on the first. Keeping this
map explicit identifies the normal velocity and the entire derivative
of the initial inclusion.
-/

open Filter Set Manifold IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Einstein (point spacetime spacePart)
open NormalFoliation (box box_source box_target box_atlas)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] {r R a Λ M T J : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ}

omit [IsManifold S ∞ Y] in
open scoped Curvature.WaveAtlas.Local in
theorem place_smooth : ContMDiff A₄ A₄ ∞ (place (a := a) (Y := Y)) := by
  rw [modelWithCornersSelf_prod]
  exact (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := interval a)).prodMap contMDiff_id

namespace PatchFamily

variable [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {P : Input L A Λ M B} {C : Cutoffs L}
    (Q : PatchFamily P C T J)

theorem chart_deriv (ha : 0 < a) (hT : 2*a < T) (α : A) (i : L.Patches)
    (p : OpenSlab a Y) (hp : p.2 ∈ L.U i) (v : TangentSpace A₄ p) :
    mvfderiv A₄ (Q.chart a ha α i) p v =
      fderiv ℝ (Q.patch α i).Z (p.1.val,L.θ i p.2)
        ((v : ℝ × X).1,Atlas.differential (L.θ_atlas i) hp.1 (v : ℝ × X).2) := by
  let c := box (center ha) (L.θ i)
  have hc := box_atlas (center ha) (L.θ_atlas i)
  have hm : p ∈ c.source := by rw [show c = _ from rfl,box_source]; exact ⟨trivial,hp.1⟩
  have hd : MDifferentiableAt A₄ D₄ (Q.patch α i).Z (c p) :=
    ((Q.patch α i).flow_setting.derivative
      ((Q.patch α i).flow_mem (mem_time hT p.1) (L.θ i p.2))).mdifferentiableAt
  have hd' := (contMDiffAt_of_mem_maximalAtlas hc hm).mdifferentiableAt (by simp)
  change mfderiv A₄ D₄ ((Q.patch α i).Z ∘ c) p v = _
  rw [mfderiv_comp_apply p hd hd',mfderiv_eq_fderiv]
  exact congrArg (fderiv ℝ (Q.patch α i).Z (p.1.val,L.θ i p.2))
    (NormalFoliation.box_deriv (center ha) (L.θ_atlas i) hm v)

theorem chart_initial (ha : 0 < a) (α : A) (i : L.Patches) (x : Y) :
    Q.chart a ha α i (center ha,x) = point 0 (L.θ i x) := by
  change point 0 ((Q.patch α i).Y (0,L.θ i x)) = _
  rw [(Q.patch α i).Y_zero]

theorem chart_initial_deriv (ha : 0 < a) (hT : 2*a < T) (α : A) (i : L.Patches)
    (x : Y) (hx : x ∈ L.U i) (v : TangentSpace S x) :
    mvfderiv A₄ (Q.chart a ha α i) (center ha,x) (0,v) =
      point 0 (Atlas.differential (L.θ_atlas i) hx.1 v) := by
  let y := L.θ i x
  let w := Atlas.differential (L.θ_atlas i) hx.1 v
  have he : (fun z : X => (Q.patch α i).Z (0,z)) = point 0 := by
    funext z
    exact congrArg (point 0) ((Q.patch α i).Y_zero z)
  have hd := (Q.patch α i).flow_setting.derivative
    ((Q.patch α i).flow_mem (mem_time hT (center ha)) y)
  have hh := DFunLike.congr_fun
    (hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (0:ℝ) y)).fderiv w
  have hi : fderiv ℝ (point 0) y = Einstein.CanonicalData.sliceIn :=
    Einstein.CanonicalData.sliceIn.fderiv
  rw [Q.chart_deriv ha hT α i _ hx]
  change fderiv ℝ (Q.patch α i).Z (0,y) (0,w) = point 0 w
  change fderiv ℝ (fun z : X => (Q.patch α i).Z (0,z)) y w =
    fderiv ℝ (Q.patch α i).Z (0,y) (0,w) at hh
  rw [he,hi] at hh
  exact hh.symm

theorem chart_block (ha : 0 < a) (hT : 2*a < T) (α : A) (i : L.Patches)
    (p : OpenSlab a Y) (hp : p.2 ∈ L.U i) (u v : TangentSpace A₄ p) :
    let D := Atlas.differential (L.θ_atlas i) hp.1
    let F := Q.chart a ha α i
    Einstein.metric (Q.G α i) (F p) (mvfderiv A₄ F p u) (mvfderiv A₄ F p v) =
      -(Einstein.NormalFlow.lapse (Q.G α i) (F p))^2 *
        (u : ℝ × X).1 * (v : ℝ × X).1 +
      Einstein.NormalFlow.sliceMetric T univ (Q.G α i) (p.1.val,L.θ i p.2)
        (D (u : ℝ × X).2) (D (v : ℝ × X).2) := by
  dsimp only
  rw [Q.chart_deriv ha hT α i p hp,Q.chart_deriv ha hT α i p hp]
  exact (Q.patch α i).flow_setting.block_metric
    ((Q.patch α i).flow_mem (mem_time hT p.1) (L.θ i p.2)) _ _

end PatchFamily
end Curvature.WaveAtlas
