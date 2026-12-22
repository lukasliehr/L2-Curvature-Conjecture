import Curvature.Optical.Negative.Rows.Divergence
import Curvature.Optical.Negative.Rows.Section
import Curvature.Optical.Negative.Mass
import Curvature.Optical.Negative.ScreenFrame

/-!
# Optical commutator rows in the signed normalization

Lemma 75.46 (`st:first-optical:fixed-ordinary:rows`). All rows use
the same normal optical data and orientation. The area form retains
its sign, so the component formulas hold in every orthonormal screen
basis. The section connection is identified with the projected one
by `projected_connection_along` and `section_levi_civita`.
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
    (f : Negative a O) (o : f.Oriented) {p : I × M} (b : Basis ι ℝ (ℝ × E))

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem ordinary_rows (hp : p ∈ O) {e : Basis (Fin 2) ℝ (f.screen.fibre p).plane}
    (he : Observer.OrthoFrame (f.screen.fibre p).gamma e) :
    letI := tangent_finite A p
    f.screen.derivative b f.L f.zeta p =
      -f.beta p - f.screen.dot f.chi (f.zeta - f.zetaBar) p ∧
    (∀ i, f.screen.divergence b f.chiHat e (e i) =
      oneFormEquiv _ (f.screen.dP f.tau p) (e i).val / 2 -
      oneFormEquiv _ (f.beta p) (e i).val + f.tau p * oneFormEquiv _ (f.kappa p) (e i).val -
      oneFormEquiv _ (f.screen.dot f.chi f.kappa p) (e i).val) ∧
    f.divZeta b p = f.mu p / 2 - f.rho p +
      f.screen.pair f.chi f.chiBar p / 2 - f.screenNorm f.zeta p ^ 2 ∧
    (∀ c i, 2 * f.exteriorZeta b (e c) (e i) =
      2 * Contraction.area (f.screen.fibre p) (o.fibre p) (e c) (e i) * f.sigmaField o p +
      (∑ j, bilinear (f.chi p) (e i) (e j) * bilinear (f.chiBar p) (e c) (e j)) -
      (∑ j, bilinear (f.chi p) (e c) (e j) * bilinear (f.chiBar p) (e i) (e j))) ∧
    f.gaussCurvature hp = -f.rho p - f.tau p * f.tauBar p / 4 +
      f.screen.pair f.chiHat f.chiBarHat p / 2 ∧
    f.screen.derivative b f.B f.chiHat p =
      f.nu p • f.chiHat p - (f.tauBar p / 2) • f.chiHat p -
        (f.tau p / 2) • f.chiBarHat p + (2 : ℝ) • f.screen.stf (f.torsionSource b) p ∧
    act f.L f.mu p + f.tau p * f.mu p =
      2 * f.screen.pair (f.zetaBar - f.zeta) (f.screen.dP f.tau) p -
      2 * f.screen.pair f.chiHat (f.screen.derivative b f.B f.chiHat) p +
      2 * f.nu p * f.screenNorm f.chiHat p ^ 2 -
      f.tau p * (2 * f.rho p + f.quadratic p) := by
  letI := tangent_finite A p
  exact ⟨f.outgoing_torsion b hp, f.div_chiHat b hp he, f.div_zeta b hp,
    fun c i => f.curl_row o b hp he (e c) (e i), f.gauss_row o hp,
    f.incoming_shear b hp, f.mass_transport b hp⟩

end Curvature.Optical.Negative
