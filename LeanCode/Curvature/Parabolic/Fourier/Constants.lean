import Curvature.Parabolic.Fourier.Basic

/-!
# Uniform plane embedding constants

The target may be any finite-dimensional real inner-product
space. No coordinate count enters the Euclidean pointwise norm.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Domain L2Class Hs MultiIndex coordinateDirections directional weight Complexified)
variable {d : ℕ} {s t : ℝ} {E : Type*} [NormedAddCommGroup E]

def CS : ℝ := max 1 (Sobolev.embeddingConstant 2 2).toReal

def CEm (m : ℕ) := (m.choose 2 : ℝ) * CS

def CE := max (CEm 4) (CEm 5)

theorem CS_one : 1 ≤ CS := le_max_left _ _
theorem CS_pos : 0 < CS := one_pos.trans_le CS_one

theorem CEm_one {m : ℕ} (hm : 2 ≤ m) : 1 ≤ CEm m :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.choose_pos hm) CS_one

theorem CE_one : 1 ≤ CE := (CEm_one (by decide : 2 ≤ 4)).trans (le_max_left _ _)
theorem CE_pos : 0 < CE := one_pos.trans_le CE_one

theorem CS_bound [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : Hs.realSpace 2 2 E) (x : Domain 2) :
    ‖Hs.realRepresentative f x‖ ≤ CS * ‖f‖ :=
  (Hs.realRepresentative_bound (by norm_num) f x).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Curvature.Parabolic
