import Curvature.Optical.Bootstrap.Resolvent.Summands.Gradient
import Curvature.Optical.Bootstrap.Resolvent.Summands.First
import Curvature.Optical.Bootstrap.Resolvent.Summands.Second

/-!
# Real summands of the massive gradient decomposition

For `st:fd112-2:resolvent`, `Resolvent.first` and `Resolvent.second`
give the two concrete pairs of input and output types. Both use the
same projection and differentiation identities in `Summand`.
-/

open scoped Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X)
open Sharp.Frame (ListSpace)
open Sobolev (Gradient)
open Massive.Commutator (tensorS)
attribute [local instance] InnerProductSpace.complexToReal

namespace Summand

variable {r : ℕ} {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {D : Massive.Block W} (S : Summand r Z D)

theorem norm_iota {u : ListSpace r} (hu : u ∈ S.valid) : ‖S.iota u‖ = ‖u‖ := by
  refine le_antisymm ((S.iota.le_of_opNorm_le S.iota_le u).trans_eq (one_mul _)) ?_
  have h := S.project.le_of_opNorm_le S.project_le (S.iota u)
  rwa [S.project_iota _ hu,one_mul] at h

/-- The extra slot rotates as a covector on both sides of the projection. -/
theorem parallel_pi [FiniteDimensional ℂ W] (g : Gradient 2 W) (i : Fin 2) :
    S.pi (D.extra.S g) i =
      tensorS ℝ r (S.pi g i) - ∑ j, Massive.turn j i • S.pi g j := by
  rw [pi_apply,Massive.Block.extra_S,map_sub,map_sum,S.parallel_project]
  simp only [map_smul,S.pi_apply]

end Summand

theorem norm_first_jmath (z : X) : ‖first.jmath z‖ = ‖z‖ := by
  change ‖jmath₁ z‖ = _
  rw [jmath₁_apply,WithLp.norm_toLp_fst,Columns.norm_includeReal]

theorem norm_second_jmath (z : ListSpace 1) : ‖second.jmath z‖ = √2 * ‖z‖ := by
  change ‖jmath₂ z‖ = _
  rw [jmath₂_apply,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    WithLp.norm_toLp_snd,Columns.norm_includeOne]

end Curvature.Optical.Bootstrap.Resolvent
