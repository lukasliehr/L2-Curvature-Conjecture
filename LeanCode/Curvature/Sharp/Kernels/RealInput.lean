import Curvature.Sharp.Kernels.Input
import Curvature.Sharp.Setting.Real

/-!
# Real blocks on L¹ + L²

Complexification is isometric on both summands and identifies
the real block with the complex block on that very input.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Gradient Hs axis classicalGradient kernel)
variable {N j : ℕ} {E : Type*} [NormedAddCommGroup E]
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : Cutoff)

theorem realBlock_l1 (j : ℕ) (u : L1Class E) :
    ‖realBlock C j (realL1 E u)‖ ≤ kernelConstant 1 * scale j * ‖u‖ := by
  rw [← Sobolev.norm_embedL2,embed_realBlock]
  exact (block_l1 C j (embedL1 u)).trans_eq (by rw [norm_embedL1])

theorem realBlock_l2_input (j : ℕ) (u : L2Class 2 E) :
    realBlock C j (realL2 E u) = realProject C j u := by
  apply Sobolev.embedL2_injective
  rw [embed_realBlock,embed_realProject]
  exact block_l2_input C j (Sobolev.embedL2 u)

theorem realBlock_sum (j : ℕ) (u : L1Class E) (v : L2Class 2 E) :
    realBlock C j (realL1 E u + realL2 E v) = realBlock C j (realL1 E u) + realProject C j v := by
  rw [map_add,realBlock_l2_input]

theorem norm_realBlock_sum (j : ℕ) (u : L1Class E) (v : L2Class 2 E) :
    ‖realBlock C j (realL1 E u + realL2 E v)‖ ≤ kernelConstant 1 * scale j * ‖u‖ + ‖v‖ := by
  rw [realBlock_sum]
  exact (norm_add_le _ _).trans (add_le_add (realBlock_l1 C j u) (norm_realProject_le C j v))

end Curvature.Sharp
