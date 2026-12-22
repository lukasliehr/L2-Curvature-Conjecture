import Curvature.Optical.Bootstrap.GraphSource.Interior

/-!
# Restriction of scalar differentials to the transported plane

For `st:fd113-1:graph-source` the screen differential on a lifted slot
is the ordinary spatial derivative of the scalar restriction. The two
curvature scalars use the same fixed-time map into the open spacetime.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData NormalFoliation
open Sharp (X)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X}

local notation "S" => 𝓘(ℝ,E)
local notation "A₀" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false

theorem dP_interior (ht : z.1 ∈ Ioo 0 s) {u : times 0 s × M → ℝ}
    (hu : ContMDiffOn A₀ 𝓘(ℝ,ℝ) ∞ u (includeInterior ⁻¹' G.d.Ω))
    {g : ℝ × X → ℝ} (he : ∀ y : X, u (G.point (z.1,y) ht) = g (z.1,y)) (v : X) :
    oneFormEquiv _ (G.d.interior.screen.dP u (G.point z ht)) (G.openLift z ht v).val =
      fderiv ℝ (fun y => g (z.1,y)) z.2 v := by
  let t : times 0 s := ⟨z.1,ht⟩
  let m := fun y => G.x (z.1,y)
  let j := fun y : M => (t,y)
  have hm : MDifferentiableAt 𝓘(ℝ,X) S m z.2 := by
    by_contra hn
    have hi : Function.Injective (mfderiv 𝓘(ℝ,X) S m z.2) :=
      G.P.immersion z (G.on_face (inside ht))
    rw [mfderiv_zero_of_not_mdifferentiableAt hn] at hi
    obtain ⟨a,b,hab⟩ := exists_pair_ne X
    exact hab (hi rfl)
  have hj : MDifferentiableAt S A₀ j (m z.2) :=
    (leaf_smooth t).mdifferentiable (by simp) _
  have hd : MDifferentiableAt A₀ 𝓘(ℝ,ℝ) u (j (m z.2)) :=
    (hu.contMDiffAt (G.d.interior.isOpen.mem_nhds (G.point_domain ht))).mdifferentiableAt
      (by simp)
  have h : (fun y => g (z.1,y)) = (u ∘ j) ∘ m := (funext he).symm
  have hcomp := mfderiv_comp_apply z.2 (hd.comp _ hj) hm v
  rw [mfderiv_eq_fderiv,mfderiv_comp_apply _ hd hj] at hcomp
  unfold j at hcomp
  rw [leaf_deriv] at hcomp
  rw [G.d.interior.screen.dP_on,h]
  exact hcomp.symm

end Curvature.Optical.Hodge.Geometry
