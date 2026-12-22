import Curvature.Optical.Negative.Bianchi.Components
import Curvature.Optical.Negative.Bianchi.Jet

/-!
# The outgoing and single spatial slot corrections

For `st:mainresultpres:retained-null:bianchi` use the pair
symmetry to expand the two differentiated slots of either pair by
the same bilinear form. All four terms are retained.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Bianchi
open NormalFoliation
open Tensor (oneFormEquiv)
open Bel.Null (Index J)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {o : f.Oriented} {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "Field" => TangentField (ℝ × E) (I × M)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def pair (a : Data (E := E) I M) {p : I × M} (x y : TangentSpace A p) :
    LinearMap.BilinForm ℝ (TangentSpace A p) :=
  letI := tangent_finite A p
  Bel.firstPair (a.smooth.curvatureTensor p) x y

theorem pair_apply (a : Data (E := E) I M) (x y z w : TangentSpace A p) :
    pair a z w x y = a.smooth.four p x y z w := by
  letI := tangent_finite A p
  rw [pair,Bel.firstPair_apply,Negative.curvature_value]

theorem slots_pairs (a : Data (E := E) I M) (D X Y Z W : Field) (p : I × M) :
    slots a.smooth D X Y Z W p =
      pair a (Z p) (W p) (a.smooth.cov D X p) (Y p) +
      pair a (Z p) (W p) (X p) (a.smooth.cov D Y p) +
      pair a (X p) (Y p) (a.smooth.cov D Z p) (W p) +
      pair a (X p) (Y p) (Z p) (a.smooth.cov D W p) := by
  simp only [slots,pair_apply]
  rw [a.smooth.pair_symmetry (X p) (Y p) (a.smooth.cov D Z p),
    a.smooth.pair_symmetry (X p) (Y p) (Z p)]

theorem J_skew (i j : Index) : J j i = -J i j := by
  fin_cases i <;> fin_cases j <;> simp [J]

namespace Frame
variable (F : Frame f o p)

private theorem outgoing_first (i : Index) :
    pair a (f.B p) (f.L p) (a.smooth.cov f.L f.B p) (F.e i p) =
      -2 * f.d p * F.comp f.betaBar i - 4 * F.comp (f.star o f.zetaBar) i * f.sigmaField o p := by
  rw [f.L_derivative_B F.hp, F.sharp, F.star]
  simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul, pair_apply, F.B_e_B_L, F.dual F.mem, J_skew i]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  ring

private theorem outgoing_third (i : Index) :
    pair a (f.B p) (F.e i p) (a.smooth.cov f.L f.B p) (f.L p) =
      f.d p * a.smooth.four p (f.B p) (f.L p) (f.B p) (F.e i p) +
      2 * F.comp f.zetaBar i * f.rho p - 2 * F.comp (f.star o f.zetaBar) i * f.sigmaField o p := by
  rw [f.L_derivative_B F.hp, F.sharp, F.star]
  have h (j : Index) : pair a (f.B p) (F.e i p) (F.e j p) (f.L p) =
      f.rho p * (if i = j then 1 else 0) - f.sigmaField o p * J i j := by
    rw [pair_apply, a.smooth.pair_symmetry, F.cross]
  simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul, h]
  rw [pair_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  fin_cases i <;> simp <;> ring

theorem slots_L (i : Index) :
    slots a.smooth f.L f.B (F.e i) f.B f.L p =
      -2 * f.d p * F.comp f.betaBar i + 6 * F.comp f.zetaBar i * f.rho p -
        6 * F.comp (f.star o f.zetaBar) i * f.sigmaField o p := by
  rw [slots_pairs, F.outgoing_first, F.outgoing_third, F.L_e, f.L_derivative_L F.hp,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, pair_apply, pair_apply, B_L_B_L]
  ring

theorem slots_A (i : Index) :
    slots a.smooth (F.e i) f.L f.B f.B f.L p =
      4 * F.comp (f.screen.dot f.chi f.betaBar) i -
      4 * F.comp (f.screen.dot f.chiBar f.beta) i := by
  have ha (j : Index) : pair a (f.B p) (f.L p) (F.e j p) (f.B p) = 2 * F.comp f.betaBar j := by
    rw [pair_apply,F.betaBar F.mem,comp]
  have hb (j : Index) : pair a (f.B p) (f.L p) (f.L p) (F.e j p) = -2 * F.comp f.beta j := by
    rw [pair_apply,F.L_e_B_L]
  have hc (j : Index) : pair a (f.L p) (f.B p) (F.e j p) (f.L p) = -2 * F.comp f.beta j := by
    rw [pair_apply,a.smooth.pair_symmetry,F.L_B_e_L]
  have hd (j : Index) : pair a (f.L p) (f.B p) (f.B p) (F.e j p) = 2 * F.comp f.betaBar j := by
    rw [pair_apply,a.smooth.pair_symmetry,F.L_B_B_e]
  rw [slots_pairs,F.e_L,F.e_B,F.dot,F.dot]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, ha,hb,hc,hd,Fin.sum_univ_two]
  ring

end Frame
end Curvature.Optical.Bianchi
