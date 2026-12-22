import Curvature.Optical.Planar.Euclidean.Real

/-!
# Bilinear coefficient arrays

For a fixed pair of orthonormal bases take the sum of the lengths of
the output vectors. This is bounded by the sum of the absolute scalar
entries in any orthonormal basis of the output space.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Planar.Euclidean
open Sobolev (Complexified)
open Sobolev.Complexified (embed)
open Sharp (coord complexBasis)

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    {V W E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup E]

section General
variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 V] [InnerProductSpace 𝕜 W]
    [InnerProductSpace 𝕜 E] (b : OrthonormalBasis ι 𝕜 V) (d : OrthonormalBasis κ 𝕜 W)
    (β : V →L[𝕜] W →L[𝕜] E)

def coeff (ij : ι × κ) := β (b ij.1) (d ij.2)

def mass : ℝ := ∑ ij, ‖coeff b d β ij‖

theorem mass_nonneg : 0 ≤ mass b d β := by unfold mass; positivity

theorem mass_eq : ENNReal.ofReal (mass b d β) = ∑ ij, ‖coeff b d β ij‖ₑ := by
  rw [mass,ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  simp only [ofReal_norm]

theorem mass_bound (e : OrthonormalBasis η 𝕜 E) :
    mass b d β ≤ ∑ i, ∑ j, ∑ k, ‖e.repr (β (b i) (d j)) k‖ := by
  rw [mass,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  change ‖β (b i) (d j)‖ ≤ _
  conv_lhs => rw [← e.sum_repr (β (b i) (d j))]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by
    rw [norm_smul,OrthonormalBasis.norm_eq_one,mul_one])

theorem bilinear (x : V) (y : W) :
    β x y = ∑ ij, (b.repr x ij.1 * d.repr y ij.2) • coeff b d β ij := by
  conv_lhs => rw [← b.sum_repr x,← d.sum_repr y]
  rw [Fintype.sum_prod_type,map_sum β,sum_apply]
  simp only [map_smul,map_sum,smul_apply,mul_smul,coeff]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

end General

section Real
variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis ι ℝ V) (d : OrthonormalBasis κ ℝ W)
    (β : V →L[ℝ] W →L[ℝ] E)

theorem bilinear_embed (x : V) (y : W) :
    embed (β x y) = ∑ ij, (coord (complexBasis b) ij.1 (embed x) *
      coord (complexBasis d) ij.2 (embed y)) • embed (coeff b d β ij) := by
  rw [bilinear b d,map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  change _ = ((complexBasis b).repr (embed x) ij.1 *
    (complexBasis d).repr (embed y) ij.2) • embed (coeff b d β ij)
  rw [Sharp.complexBasis_repr,Sharp.complexBasis_repr,← Complex.ofReal_mul,
    Complex.coe_smul,map_smul]

end Real

def singleCost := max Sharp.IntegratedDerivative.cost multiplierCost

theorem singleCost_pos : 0 < singleCost := multiplierCost_pos.trans_le (le_max_right _ _)

end Curvature.Optical.Planar.Euclidean
