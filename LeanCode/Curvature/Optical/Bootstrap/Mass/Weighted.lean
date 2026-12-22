import Curvature.Optical.Bootstrap.Mass.Contraction

/-!
# Weighted torsion gradient in the mass equation

The covariant product rule is applied before any substitution for the
two weak derivatives. Its first lower slot is the derivative slot.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M} (b : Basis ι ℝ (ℝ × E))

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def weightedTorsion := f.screen.screenDerivative b (a.lapseValue • f.zeta)
def lapseTorsion := f.screen.outer (f.screen.dP a.lapseValue) f.zeta

theorem weighted_torsion_apply (hp : p ∈ O) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.weightedTorsion b p) x y =
      bilinear (f.lapseTorsion p) x y + a.lapseValue p * bilinear (f.torsionGradient b p) x y := by
  letI := tangent_finite A p
  let X : TangentField (ℝ × E) (I × M) := fun _ => (x.val : ℝ × E)
  have he : x.val = X p := rfl
  have hx : X p ∈ (f.screen.fibre p).plane := x.property
  rw [weightedTorsion,torsionGradient,lapseTorsion,f.screen.outer_apply,
    f.screen.dP_apply,Screen.proj_eq _ x.property,he,
    f.screen.gradient_apply b _ X hx,f.screen.gradient_apply b _ X hx,
    ScreenField.derivative,ScreenField.derivative,f.screen.projectForm_one,
    f.screen.projectForm_one,LinearMap.comp_apply,LinearMap.comp_apply,Screen.proj_eq _ y.property,
    Tensor.covAlong_leibniz a.smooth X f.isOpen hp (f.isForm_zeta b).1 a.lapse_smooth.contMDiffOn,
    map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  rfl

theorem weighted_torsion (hp : p ∈ O) :
    f.screen.pair f.chiHat (f.weightedTorsion b) p =
      f.screen.pair f.chiHat f.lapseTorsion p +
        a.lapseValue p * f.screen.pair f.chiHat (f.torsionGradient b) p := by
  letI := tangent_finite A p
  obtain ⟨e,he⟩ := f.screenBasis hp
  rw [f.screen.pair_sum hp he,f.screen.pair_sum hp he,f.screen.pair_sum hp he]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [f.weighted_torsion_apply b hp]
  ring

theorem weighted_mass (hp : p ∈ O) :
    let n := a.lapseValue p
    n * act f.L f.mu p =
      -n * f.tau p * f.mu p +
      2 * n * f.screen.pair (f.zetaBar - f.zeta) (f.screen.dP f.tau) p -
      4 * f.screen.pair f.chiHat (f.weightedTorsion b) p -
      2 * f.tau p * (n * f.rho p) +
      4 * f.screen.pair f.chiHat f.lapseTorsion p -
      4 * n * f.screen.pair f.chiHat f.torsionSquare p +
      n * f.tauBar p * f.screenNorm f.chiHat p^2 +
      n * f.tau p * f.screen.pair f.chiHat f.chiBarHat p -
      n * f.tau p * f.quadratic p := by
  dsimp only
  rw [f.reduced_mass b hp,f.weighted_torsion b hp]
  ring

end Curvature.Optical.Negative
