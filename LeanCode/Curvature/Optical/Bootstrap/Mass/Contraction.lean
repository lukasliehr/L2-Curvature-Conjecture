import Curvature.Optical.Negative.Mass
import Curvature.Optical.Negative.Incoming

/-!
# Contracting the incoming shear in the mass equation

For `st:fd112-2:mass-row`, pair with the trace-free outgoing
shear. The skew part of a general matrix and its scalar metric
part pair to zero even when its input is not symmetric.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M} (b : Basis ι ℝ (ℝ × E))

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem shear_pair_stf (hp : p ∈ O) (F : Tensor.Field (ℝ × E) (I × M) 0 2) :
    f.screen.pair f.chiHat (f.screen.stf F) p = f.screen.pair f.chiHat F p := by
  letI := tangent_finite A p
  obtain ⟨e,he⟩ := f.screenBasis hp
  have hc := (f.traces hp he).1
  rw [f.screen.pair_sum hp he,f.screen.pair_sum hp he]
  simp only [Fin.sum_univ_two,f.screen.stf_apply hp f.dimension_four,f.chiHat_apply hp,
    hc,he _ _,if_true,if_false,Fin.zero_ne_one,(by decide : (1:Fin 2) ≠ 0),f.phase.chi_symm hp (e 1) (e 0)]
  ring

theorem shear_pair_add (hp : p ∈ O) (F G : Tensor.Field (ℝ × E) (I × M) 0 2) :
    f.screen.pair f.chiHat (F+G) p =
      f.screen.pair f.chiHat F p + f.screen.pair f.chiHat G p := by
  letI := tangent_finite A p
  obtain ⟨e,he⟩ := f.screenBasis hp
  rw [f.screen.pair_sum hp he,f.screen.pair_sum hp he,f.screen.pair_sum hp he]
  simp only [Pi.add_apply,bilinear_apply,value,map_add,mul_add,Finset.sum_add_distrib]

theorem incoming_contraction (hp : p ∈ O) :
    -2 * f.screen.pair f.chiHat (f.screen.derivative b f.B f.chiHat) p +
      2 * f.nu p * f.screenNorm f.chiHat p^2 =
    f.tauBar p * f.screenNorm f.chiHat p^2 + f.tau p * f.screen.pair f.chiHat f.chiBarHat p -
      4 * f.screen.pair f.chiHat (f.torsionGradient b) p -
      4 * f.screen.pair f.chiHat f.torsionSquare p := by
  letI := tangent_finite A p
  obtain ⟨e,he⟩ := f.screenBasis hp
  have hh : f.screen.pair f.chiHat (f.screen.derivative b f.B f.chiHat) p =
      f.nu p * f.screen.normSq f.chiHat p -
      f.tauBar p / 2 * f.screen.normSq f.chiHat p -
      f.tau p / 2 * f.screen.pair f.chiHat f.chiBarHat p +
      2 * f.screen.pair f.chiHat (f.screen.stf (f.torsionSource b)) p := by
    rw [ScreenField.normSq,f.screen.pair_sum hp he,f.screen.pair_sum hp he,
      f.screen.pair_sum hp he,f.screen.pair_sum hp he]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [f.incoming_shear_apply b hp]
    ring
  rw [hh,f.shear_pair_stf hp,torsionSource,f.shear_pair_add hp,f.chiHat_sq hp]
  ring

theorem reduced_mass (hp : p ∈ O) :
    act f.L f.mu p =
      -f.tau p * f.mu p +
      2 * f.screen.pair (f.zetaBar - f.zeta) (f.screen.dP f.tau) p -
      4 * f.screen.pair f.chiHat (f.torsionGradient b) p -
      2 * f.tau p * f.rho p -
      4 * f.screen.pair f.chiHat f.torsionSquare p +
      f.tauBar p * f.screenNorm f.chiHat p^2 + f.tau p * f.screen.pair f.chiHat f.chiBarHat p -
      f.tau p * f.quadratic p := by
  linarith only [f.mass_transport b hp,f.incoming_contraction b hp]

end Curvature.Optical.Negative
