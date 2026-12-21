import Curvature.Bel.Causal.Vector
import Curvature.DivCurl.CurvatureUpper

/-!
# Pressure in the adapted frame

For `st:fd181-1:regional-algebra`, the norm used for the pressure is
the Frobenius norm. Apply the stress estimate before using the exact
observer density, retaining its numerical factor 1/8.
-/

open Module
open scoped ContDiff Manifold Real
noncomputable section

namespace Curvature.Regional

open Bel DivCurl

def pressure (q : Components) : Block := Matrix.of fun i j => q i.succ j.succ 0 0

def pressureConstant : ℝ := (√3 + 2) / 8

theorem pressureConstant_nonneg : 0 ≤ pressureConstant := by unfold pressureConstant; positivity

theorem block_scale (a : ℝ) (M : Block) : blockNorm (a • M) = |a| * blockNorm M := by
  simp only [blockNorm_eq,arrayNorm_eq]
  exact norm_smul a (WithLp.toLp 2 (fun p : Spatial × Spatial => M p.1 p.2) : EuclideanSpace ℝ _)

theorem pressure_bound {q : Components} {A B : Block} (hs : PairInvariant q)
    (he : ∀ i j : Spatial, q 0 0 i.succ j.succ =
      delta i j * energy A B - 2 * stress A B i j) :
    (pressure q).IsSymm ∧ blockNorm (pressure q) ≤ (√3 + 2) * energy A B := by
  refine ⟨Matrix.IsSymm.ext (fun i j => hs.first j.succ i.succ 0 0),?_⟩
  have hp : pressure q = energy A B • kronecker - (2:ℝ) • stress A B := by
    ext i j
    rw [pressure,Matrix.of_apply,hs.exchange,he,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.smul_apply,kronecker,Matrix.of_apply,smul_eq_mul,smul_eq_mul,mul_comm (energy A B)]
  rw [hp]
  refine (blockNorm_sub _ _).trans ?_
  rw [block_scale,block_scale,kronecker_norm,abs_of_nonneg (energy_nonneg _ _),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [stress_bound A B]

end Curvature.Regional
