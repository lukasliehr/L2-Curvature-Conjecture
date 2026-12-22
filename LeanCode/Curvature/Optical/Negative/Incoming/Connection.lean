import Curvature.Optical.Negative.Incoming.Operations
import Curvature.Optical.Negative.Torsion.Connection
import Curvature.Geometry.OpticalEvolution.Curvature

/-!
# Resolving the incoming curvature commutator

Lemma 75.42 (`st:fd109-2:incoming-full`). Compute the three terms
on a pair of arbitrary local screen fields. The projected derivative
of the second test field is removed by the covariant product rule.
The corresponding term in the first slot cancels with the bracket.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}
    {W : Set (I × M)} {ho : IsOpen W} {hw : W ⊆ O}
    {X Y : TangentField (ℝ × E) (I × M)}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem derivative_B_L_pair (hp : p ∈ O) (y : (f.screen.fibre p).plane) :
    a.metric p (a.smooth.cov f.B f.L p) y.val = 2 * oneFormEquiv _ (f.zeta p) y.val := by
  rw [f.B_derivative_L hp, map_add, add_apply, map_smul, smul_apply, f.L_screen y,
    smul_zero, zero_add, map_smul, smul_apply, smul_eq_mul, f.screen.sharp_pair]

private theorem incoming_test_slot (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov X f.L p) (a.smooth.cov f.B Y p) =
      bilinear (f.chi p) (X p) (f.screen.vectorDerivative f.B Y p) +
        2 * oneFormEquiv _ (f.kappa p) (X p) * oneFormEquiv _ (f.zeta p) (Y p) := by
  letI := tangent_finite A p
  have hm : f.screen.vectorDerivative f.B Y p ∈ (f.screen.fibre p).plane :=
    (f.screen.validAt (hw hp)).proj_mem _
  rw [f.B_derivative_screen hp hY, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    f.phase.chi_pair p X (hX.2 p hp) hm, SmoothMetric.cov, f.phase.generator_D_null (hw hp),
    f.derivative_L_B_pair (hw hp) _ (hX.2 p hp)]
  ring

variable (b : Basis ι ℝ (ℝ × E))

theorem incoming_first (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov f.B (a.smooth.cov X f.L) p) (Y p) =
      bilinear (f.screen.derivative b f.B f.chi p) (X p) (Y p) +
      bilinear (f.chi p) (f.screen.vectorDerivative f.B X p) (Y p) -
        2 * oneFormEquiv _ (f.kappa p) (X p) * oneFormEquiv _ (f.zeta p) (Y p) := by
  letI := tangent_finite A p
  have he : (fun q => value (f.chi q) ![X q,Y q]) =ᶠ[𝓝 p]
      fun q => a.metric q (a.smooth.cov X f.L q) (Y q) := by
    filter_upwards [ho.eventually_mem hp] with q hq
    letI := tangent_finite A q
    rw [value_two]
    exact f.phase.chi_pair q X (hX.2 q hq) (hY.2 q hq)
  have hc : act f.B (fun q => value (f.chi q) ![X q,Y q]) p =
      act f.B (fun q => a.metric q (a.smooth.cov X f.L q) (Y q)) p :=
    DFunLike.congr_fun (he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))) (f.B p)
  rw [f.screen.derivative_two hp (f.phase.isForm_chi b) hX hY, hc,
    (a.smooth.isLeviCivitaOn ho).compatible (f.phase.smooth_Lbar.mono hw)
      (a.smooth.cov_smooth ho hX.1 (f.phase.smooth_L.mono hw)) hY.1 p hp,
    f.incoming_test_slot hp hX hY]
  ring

theorem incoming_second (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov X (a.smooth.cov f.B f.L) p) (Y p) =
      f.nu p * bilinear (f.chi p) (X p) (Y p) +
        2 * bilinear (f.screen.screenDerivative b f.zeta p) (X p) (Y p) := by
  letI := tangent_finite A p
  let u := fun q => oneFormEquiv _ (f.zeta q) (Y q)
  have hu : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ u W := by
    refine (smooth_value (X := fun _ => Y) ho (regular_mono (f.isForm_zeta b).1 hw)
      (fun _ => hY.1)).congr ?_
    intro q _
    letI := tangent_finite A q
    exact (value_one (f.zeta q) (fun _ => Y q)).symm
  have he : (fun q => a.metric q (a.smooth.cov f.B f.L q) (Y q)) =ᶠ[𝓝 p] (2 : ℝ) • u :=
    (ho.eventually_mem hp).mono fun _ hq => f.derivative_B_L_pair (hw hq) ⟨_,hY.2 _ hq⟩
  have hc : act X (fun q => a.metric q (a.smooth.cov f.B f.L q) (Y q)) p = 2 * act X u p := by
    refine (DFunLike.congr_fun (he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))) (X p)).trans ?_
    change mvfderiv A ((fun _ => (2 : ℝ)) * u) p (X p) = _
    rw [mvfderiv_mul mdifferentiableAt_const
      ((hu.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)),
      mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul]
    rfl
  have hl : a.metric p (f.L p) (a.smooth.cov X Y p) = -bilinear (f.chi p) (X p) (Y p) := by
    rw [f.phase.chi_pair p X (hX.2 p hp) (hY.2 p hp)]
    exact eq_neg_of_add_eq_zero_right (Phase.pair_constant (a := a) (f.phase.smooth_L.mono hw)
      hY.1 (fun _ hq => f.L_screen ⟨_,hY.2 _ hq⟩) ho hp (X p))
  have hz : a.metric p (f.screen.sharp f.zeta p) (a.smooth.cov X Y p) =
      oneFormEquiv _ (f.zeta p) (f.screen.vectorDerivative X Y p) := by
    let z : (f.screen.fibre p).plane := ⟨_,f.screen.sharp_mem (hw hp) f.zeta⟩
    let w : (f.screen.fibre p).plane := ⟨_,(f.screen.validAt (hw hp)).proj_mem (a.smooth.cov X Y p)⟩
    change _ = oneFormEquiv _ (f.zeta p) w.val
    rw [← f.screen.sharp_pair f.zeta w, a.metric_symm p _ (a.smooth.cov X Y p),
      a.metric_symm p _ w.val]
    exact ((f.screen.fibre p).proj_pair _ z).symm
  rw [(a.smooth.isLeviCivitaOn ho).compatible hX.1
    (a.smooth.cov_smooth ho (f.phase.smooth_Lbar.mono hw) (f.phase.smooth_L.mono hw)) hY.1 p hp,
    f.B_derivative_L (hw hp), map_add, add_apply, map_smul, smul_apply,
    map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hl, hz] at hc
  rw [f.screen.gradient_apply b f.zeta X (hX.2 p hp), f.screen.derivative_one hp (f.isForm_zeta b) hY]
  dsimp only [u] at hc
  linarith only [hc]

theorem incoming_bracket (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov (mlieBracket A f.B X) f.L p) (Y p) =
      bilinear (f.chi p) (f.screen.vectorDerivative f.B X p) (Y p) -
      bilinear (f.screen.orderedProduct f.chiBar f.chi p) (X p) (Y p) +
      2 * (oneFormEquiv _ (f.zeta p) (X p) - oneFormEquiv _ (f.kappa p) (X p)) *
        oneFormEquiv _ (f.zeta p) (Y p) := by
  letI := tangent_finite A p
  let x : (f.screen.fibre p).plane := ⟨_,hX.2 p hp⟩
  let y : (f.screen.fibre p).plane := ⟨_,hY.2 p hp⟩
  have hm : f.screen.vectorDerivative f.B X p ∈ (f.screen.fibre p).plane :=
    (f.screen.validAt (hw hp)).proj_mem _
  have hl : a.metric p (a.smooth.vectorDerivative f.L p (f.L p)) (Y p) = 0 := by
    change a.metric p (a.smooth.cov f.L f.L p) _ = _
    rw [f.L_derivative_L (hw hp), map_smul, smul_apply, f.L_screen y, smul_zero]
  have hb : a.metric p (a.smooth.vectorDerivative f.L p (f.B p)) (Y p) =
      2 * oneFormEquiv _ (f.zeta p) (Y p) := f.derivative_B_L_pair (hw hp) y
  rw [SmoothMetric.cov, f.B_bracket_screen hp hX, f.screen.orderedProduct_apply _ _ x y,
    f.phase.chi_apply, f.phase.chi_apply, Screen.proj_eq _ hm, Screen.proj_eq _ y.property,
    Screen.proj_eq _ ((f.screen.validAt (hw hp)).sharpLeft_mem _ _)]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, hl, hb]
  ring

end Curvature.Optical.Negative
