import Curvature.Sharp.Kernels.Blocks
import Curvature.Sharp.Setting.Membership

/-!
# Input on the algebraic sum L¹ + L²

Use the shared realization in order minus two. The action on
the second summand equals the self-adjoint L² multiplier.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Gradient Hs axis classicalGradient kernel)
variable {N j : ℕ} {E : Type*} [NormedAddCommGroup E]
variable [InnerProductSpace ℂ E] [CompleteSpace E] (C : Cutoff)

theorem block_l1 (j : ℕ) (u : L1Class E) :
    ‖block C j (l1 E u)‖ ≤ kernelConstant 1 * scale j * ‖u‖ :=
  block_integral_bound C j (l1 E u) u (frequency_l1 u)

theorem block_l2_input (j : ℕ) (u : L2Class 2 E) :
    block C j (l2 E u) = project C j u := by
  apply (Lp.fourierTransformₗᵢ X E).injective
  apply Lp.ext
  refine (block_fourier C j (l2 E u)).trans (EventuallyEq.trans ?_ (project_fourier C j u).symm)
  exact (frequency_l2 u).mono fun _ he => congrArg (_ • ·) he

theorem block_sum (j : ℕ) (u : L1Class E) (v : L2Class 2 E) :
    block C j (l1 E u + l2 E v) = block C j (l1 E u) + project C j v := by
  rw [map_add,block_l2_input]

theorem norm_block_sum (j : ℕ) (u : L1Class E) (v : L2Class 2 E) :
    ‖block C j (l1 E u + l2 E v)‖ ≤ kernelConstant 1 * scale j * ‖u‖ + ‖v‖ := by
  rw [block_sum]
  exact (norm_add_le _ _).trans (add_le_add (block_l1 C j u) (norm_project_le C j v))

end Curvature.Sharp
