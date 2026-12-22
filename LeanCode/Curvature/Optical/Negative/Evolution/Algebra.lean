import Curvature.Optical.Negative.Frame
import Curvature.Geometry.OpticalCurvature.Ricci

/-!
# Screen contractions and the normal curvature

Lemma 73.4 (`st:mainresultpres:retained-null:lapse`). The time and
spatial normal component of curvature equals a quarter of the B,L,B,L
entry. The pairing formulas use the actual projected extensions,
including the lapse differential on the free screen slot.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

namespace ScreenField

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {U : Set M} {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g}
    (s : ScreenField hg U) {p : M} {r : ℕ}

theorem pair_add_left (F G H : Tensor.Field E M 0 r) (p : M) :
    s.pair (F + G) H p = s.pair F H p + s.pair G H p := by
  simp only [pair, projectForm, Pi.add_apply, map_add, LinearMap.add_apply]

theorem pair_add_right (F G H : Tensor.Field E M 0 r) (p : M) :
    s.pair F (G + H) p = s.pair F G p + s.pair F H p := by
  simp only [pair, projectForm, Pi.add_apply, map_add]

theorem pair_sub_left (F G H : Tensor.Field E M 0 r) (p : M) :
    s.pair (F - G) H p = s.pair F H p - s.pair G H p := by
  simp only [pair, projectForm, Pi.sub_apply, map_sub, LinearMap.sub_apply]

theorem pair_sub_right (F G H : Tensor.Field E M 0 r) (p : M) :
    s.pair F (G - H) p = s.pair F G p - s.pair F H p := by
  simp only [pair, projectForm, Pi.sub_apply, map_sub]

theorem pair_neg_left (F G : Tensor.Field E M 0 r) (p : M) :
    s.pair (-F) G p = -s.pair F G p := by
  simp only [pair, projectForm, Pi.neg_apply, map_neg, LinearMap.neg_apply]

theorem pair_smul_right (F G : Tensor.Field E M 0 r) (c : ℝ) (p : M) :
    s.pair F (c • G) p = c * s.pair F G p := by
  simp only [pair, projectForm, Pi.smul_apply, map_smul, smul_eq_mul]

theorem pair_sharp_sharp (hp : p ∈ U) (F G : Tensor.Field E M 0 1) :
    g p (s.sharp F p) (s.sharp G p) = s.pair F G p :=
  (s.sharp_pair F ⟨_,s.sharp_mem hp G⟩).trans (s.pair_sharp hp F G).symm

end ScreenField

namespace Negative
open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def rho (p : I × M) := a.smooth.four p (f.B p) (f.L p) (f.B p) (f.L p) / 4

def qb := act f.B f.b - f.b * f.nu

def quadratic (p : I × M) :=
  2 * f.screen.normSq f.kappa p + 4 * f.screen.pair f.kappa f.zeta p -
    2 * f.screen.pair (f.kappa + f.zeta) f.v p

theorem screenNorm_sq (hp : p ∈ O) {r : ℕ} (F : Tensor.Field (ℝ × E) (I × M) 0 r) :
    f.screenNorm F p ^ 2 = f.screen.normSq F p := by
  letI := tangent_finite A p
  apply Real.sq_sqrt
  obtain ⟨e,he⟩ := (f.screen.validAt hp).ortho
  refine le_of_le_of_eq ?_ ((f.screen.validAt hp).pair_ortho he (F p) (F p)).symm
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem four_BL (x y : TangentSpace A p) :
    a.smooth.four p (f.B p) (f.L p) x y = 2 * a.smooth.four p (a.T p) (f.V p) x y := by
  have he (v w : TangentSpace A p) :
      a.smooth.four p (f.B p) v x y = a.smooth.four p (a.T p) v x y -
        a.smooth.four p (f.V p) v x y ∧
      a.smooth.four p (f.L p) w x y = a.smooth.four p (a.T p) w x y +
        a.smooth.four p (f.V p) w x y := by
    constructor
    · simp only [← a.smooth.ricciEndomorphism_pair, show f.B p = a.T p - f.V p from rfl,
        map_sub, sub_apply]
    · simp only [← a.smooth.ricciEndomorphism_pair, show f.L p = a.T p + f.V p from rfl,
        map_add, add_apply]
  rw [(he (f.L p) (f.V p)).1, a.smooth.four_swap_first (a.T p) (f.L p),
    a.smooth.four_swap_first (f.V p) (f.L p), (he (f.L p) (a.T p)).2,
    (he (f.L p) (f.V p)).2]
  linarith only [a.smooth.four_swap_first (p := p) (a.T p) (a.T p) x y,
    a.smooth.four_swap_first (p := p) (f.V p) (f.V p) x y,
    a.smooth.four_swap_first (p := p) (f.V p) (a.T p) x y]

theorem rho_eq (p : I × M) :
    f.rho p = a.smooth.four p (f.V p) (a.T p) (f.V p) (a.T p) := by
  rw [rho, f.four_BL, a.smooth.pair_symmetry (a.T p) (f.V p), f.four_BL,
    a.smooth.four_swap_first (a.T p), a.smooth.four_swap_last (f.V p) (a.T p), neg_neg]
  ring

theorem dP_b (hp : p ∈ O) :
    f.screen.dP f.b p = f.b p • (f.zeta p - f.kappa p) := by
  apply (oneFormEquiv _).injective
  ext x
  rw [f.screen.dP_apply, zeta, Pi.add_apply, add_sub_cancel_left, map_smul, LinearMap.smul_apply,
    f.screen.dP_apply, f.log_b_derivative hp, smul_eq_mul,
    mul_inv_cancel_left₀ (f.phase.positive_b hp).ne']

theorem pair_dP_b (hp : p ∈ O) (F : Tensor.Field (ℝ × E) (I × M) 0 1) :
    f.screen.pair F (f.screen.dP f.b) p =
      f.b p * (f.screen.pair F f.zeta p - f.screen.pair F f.kappa p) := by
  rw [ScreenField.pair, ScreenField.projectForm, ScreenField.projectForm, f.dP_b hp,
    map_smul, map_sub, map_smul, map_sub, smul_eq_mul]
  rfl

theorem correction (hp : p ∈ O) :
    -f.b p * f.quadratic p + 2 * f.screen.pair (f.zetaBar - f.zeta) (f.screen.dP f.b) p =
      -2 * f.b p * f.screen.pair f.zeta (f.zeta + (2 : ℝ) • f.kappaBar) p := by
  rw [f.pair_dP_b hp, quadratic, zetaBar, kappaBar, ScreenField.normSq]
  simp only [f.screen.pair_sub_left, f.screen.pair_add_left, f.screen.pair_neg_left,
    f.screen.pair_add_right, f.screen.pair_smul_right, f.screen.pair_sub_right]
  rw [f.screen.pair_symm hp f.zeta f.kappa, f.screen.pair_symm hp f.v f.kappa,
    f.screen.pair_symm hp f.v f.zeta]
  ring

end Negative
end Curvature.Optical
