import Curvature.WaveAtlas.Exit.Bounds

/-!
# The overlap chart of uniform radius

For `st:fd203-3:local`, construct a diffeomorphism onto the
second coordinate image using the original smooth charts. The
first source is exactly the desired open ball. Both its label
image and the second coordinate image have the required margins
in the larger vacuum domains.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ}

theorem Input.exit (P : Input L A Λ M B) (α : A) (i j : L.Patches)
    {x : Y} (hi : x ∈ L.U i) (hj : x ∈ L.U j) : Nonempty (Exit.Data L i j x Λ) := by
  let c := Exit.shifted (L.θ i) x
  let d := L.θ j
  let U := ball (0:X) (2*(r/(16*Λ)))
  let e := (c.symm.trans d).restrOpen U isOpen_ball
  have ha := P.controlled α
  have hc : c ∈ maximalAtlas S ∞ Y := Exit.shifted_atlas (L.θ_atlas i) x
  have hd : d ∈ maximalAtlas S ∞ Y := L.θ_atlas j
  have ho (y) (hy : y ∈ U) := Exit.overlap (P.metric α) ha hi hj hy
  have hl (y) (hy : y ∈ U) : ‖y+L.θ i x-L.θ i x‖ < r/4 := by
    rw [add_sub_cancel_right]
    exact Exit.first_small ha hy
  have hs : e.source = U := by
    apply inter_eq_right.mpr
    intro y hy
    exact ⟨Exit.inside hi (hl y hy).le,(ho y hy).1⟩
  have hu : ContDiffOn ℝ ∞ e e.source := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_of_mem_maximalAtlas hd).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono (fun _ hx => hx.1.1))
      (fun _ hx => hx.1.2)
  have hv : ContDiffOn ℝ ∞ e.symm e.target := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_of_mem_maximalAtlas hc).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hd).mono (fun _ hx => hx.1.1))
      (fun _ hx => hx.1.2)
  exact ⟨⟨e,hs,hu,hv,fun _ _ => rfl,
    fun y hy => (ho y (hs.le hy)).1,fun y hy => Exit.inside hi (hl y (hs.le hy)).le,
    fun y hy => d.map_source (ho y (hs.le hy)).1,fun y hy => (ho y (hs.le hy)).2,
    fun y hy => Exit.margin hi (hl y (hs.le hy)),
    fun y hy => Exit.margin hj (ho y (hs.le hy)).2⟩⟩

end Curvature.WaveAtlas
