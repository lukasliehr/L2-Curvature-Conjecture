import Curvature.Optical.Negative.Frame.Pair

/-!
# Connection of the normalized null pair and the screen frame

Lemma 73.3 (`st:mainresultpres:retained-null:frame`). The screen
derivative rows hold for every smooth local screen vector, so apply
in particular to each member of any local orthonormal frame. The
commutator is computed both as a vector and on smooth scalar tests.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem local_frame (hp : p ∈ O) :
    ∃ (W : Set (I × M)) (ho : IsOpen W) (hw : W ⊆ O)
      (e : Fin 2 → TangentField (ℝ × E) (I × M)),
      p ∈ W ∧ (f.screen.restrict ho hw).IsFrame e := by
  have H := f.screen.local_frame hp
  rw [f.dimension_four] at H
  exact H

theorem L_screen (x : (f.screen.fibre p).plane) : a.metric p (f.L p) x.val = 0 := by
  change a.metric p (a.T p + f.V p) x.val = _
  rw [map_add, add_apply]
  exact (congrArg₂ (· + ·) x.property.1 x.property.2).trans (zero_add _)

theorem B_screen (x : (f.screen.fibre p).plane) : a.metric p (f.B p) x.val = 0 := by
  change a.metric p (a.T p - f.V p) x.val = _
  rw [map_sub, sub_apply]
  exact (congrArg₂ (· - ·) x.property.1 x.property.2).trans (sub_zero _)

theorem null_split (hp : p ∈ O) (w : TangentSpace A p) :
    w = (f.screen.fibre p).proj w - (a.metric p w (f.B p) / 2) • f.L p -
      (a.metric p w (f.L p) / 2) • f.B p := by
  rw [f.project_eq hp, show f.L p = a.T p + f.V p from rfl,
    show f.B p = a.T p - f.V p from rfl, map_sub, map_add]
  module

section Local

variable {W : Set (I × M)} {ho : IsOpen W} {hw : W ⊆ O}
    {e : TangentField (ℝ × E) (I × M)}

/-- The two complementary terms come from differentiating orthogonality.
The derivative direction Z need not be tangent to the screen. -/
theorem derivative_screen (hp : p ∈ W) (he : (f.screen.restrict ho hw).IsVector e)
    (Z : TangentField (ℝ × E) (I × M)) :
    a.smooth.cov Z e p = f.screen.vectorDerivative Z e p +
      (a.metric p (a.smooth.cov Z f.B p) (e p) / 2) • f.L p +
      (a.metric p (a.smooth.cov Z f.L p) (e p) / 2) • f.B p := by
  have hL : a.metric p (a.smooth.cov Z e p) (f.L p) =
      -a.metric p (a.smooth.cov Z f.L p) (e p) := by
    have H := Phase.pair_constant (a := a) (f.phase.smooth_L.mono hw) he.1
      (fun q hq => f.L_screen ⟨_,he.2 q hq⟩) ho hp (Z p)
    rw [a.metric_symm p (f.L p)] at H
    exact eq_neg_of_add_eq_zero_right H
  have hB : a.metric p (a.smooth.cov Z e p) (f.B p) =
      -a.metric p (a.smooth.cov Z f.B p) (e p) := by
    have H := Phase.pair_constant (a := a) (f.phase.smooth_Lbar.mono hw) he.1
      (fun q hq => f.B_screen ⟨_,he.2 q hq⟩) ho hp (Z p)
    rw [a.metric_symm p (f.B p)] at H
    exact eq_neg_of_add_eq_zero_right H
  have H := f.null_split (hw hp) (a.smooth.cov Z e p)
  rw [hB, hL, neg_div, neg_div, neg_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add] at H
  exact H

theorem L_derivative_screen (hp : p ∈ W) (he : (f.screen.restrict ho hw).IsVector e) :
    a.smooth.cov f.L e p = f.screen.vectorDerivative f.L e p +
      oneFormEquiv _ (f.zetaBar p) (e p) • f.L p := by
  let x : (f.screen.fibre p).plane := ⟨_,he.2 p hp⟩
  have hb : a.metric p (a.smooth.cov f.L f.B p) (e p) = 2 * oneFormEquiv _ (f.zetaBar p) (e p) := by
    rw [f.L_derivative_B (hw hp), map_add, add_apply, map_smul, smul_apply, f.B_screen x,
      smul_zero, zero_add, map_smul, smul_apply, smul_eq_mul, f.screen.sharp_pair _ x]
  have hl : a.metric p (a.smooth.cov f.L f.L p) (e p) = 0 := by
    rw [f.L_derivative_L (hw hp), map_smul, smul_apply, f.L_screen x, smul_zero]
  rw [f.derivative_screen hp he, hb, hl, zero_div, zero_smul, add_zero, mul_div_cancel_left₀]
  norm_num

theorem B_derivative_screen (hp : p ∈ W) (he : (f.screen.restrict ho hw).IsVector e) :
    a.smooth.cov f.B e p = f.screen.vectorDerivative f.B e p +
      oneFormEquiv _ (f.xi p) (e p) • f.L p + oneFormEquiv _ (f.zeta p) (e p) • f.B p := by
  let x : (f.screen.fibre p).plane := ⟨_,he.2 p hp⟩
  have hb : a.metric p (a.smooth.cov f.B f.B p) (e p) = 2 * oneFormEquiv _ (f.xi p) (e p) := by
    rw [f.B_derivative_B (hw hp), map_add, add_apply, map_smul, smul_apply, f.B_screen x,
      smul_zero, zero_add, map_smul, smul_apply, smul_eq_mul, f.screen.sharp_pair _ x]
  have hl : a.metric p (a.smooth.cov f.B f.L p) (e p) = 2 * oneFormEquiv _ (f.zeta p) (e p) := by
    rw [f.B_derivative_L (hw hp), map_add, add_apply, map_smul, smul_apply, f.L_screen x,
      smul_zero, zero_add, map_smul, smul_apply, smul_eq_mul, f.screen.sharp_pair _ x]
  rw [f.derivative_screen hp he, hb, hl, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem screen_derivative_screen (hp : p ∈ W) (he : (f.screen.restrict ho hw).IsVector e)
    (X : TangentField (ℝ × E) (I × M)) (hx : X p ∈ (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    a.smooth.cov X e p = f.screen.vectorDerivative X e p +
      (bilinear (f.chiBar p) (X p) (e p) / 2) • f.L p +
      (bilinear (f.chi p) (X p) (e p) / 2) • f.B p := by
  letI := tangent_finite A p
  have h : e p ∈ (f.screen.fibre p).plane := he.2 p hp
  rw [f.chiBar_apply, f.phase.chi_apply, Screen.proj_eq _ hx, Screen.proj_eq _ h]
  exact f.derivative_screen hp he X

end Local

theorem bracket (hp : p ∈ O) :
    mlieBracket A f.L f.B p = f.d p • f.B p - f.nu p • f.L p +
      (2 : ℝ) • f.screen.sharp (f.zetaBar - f.zeta) p := by
  rw [← (a.smooth.isLeviCivitaOn f.isOpen).torsion f.phase.smooth_L f.phase.smooth_Lbar p hp,
    f.L_derivative_B hp, f.B_derivative_L hp, f.screen.sharp_sub, smul_sub]
  abel

theorem bracket_action (hp : p ∈ O) (u : I × M → ℝ) :
    act (mlieBracket A f.L f.B) u p = f.d p * act f.B u p - f.nu p * act f.L u p +
      2 * f.screen.pair (f.zetaBar - f.zeta) (f.screen.dP u) p := by
  rw [act, f.bracket hp, map_add, map_sub, map_smul, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, f.screen.pair_symm hp, f.screen.pair_sharp hp,
    f.screen.dP_apply, Screen.proj_eq _ (f.screen.sharp_mem hp _)]
  rfl

theorem scalar_commutator (hp : p ∈ O) {u : I × M → ℝ} (hu : ContMDiffOn A 𝓘(ℝ,ℝ) 2 u O) :
    act f.L (act f.B u) p - act f.B (act f.L u) p =
      f.d p * act f.B u p - f.nu p * act f.L u p +
      2 * f.screen.pair (f.zetaBar - f.zeta) (f.screen.dP u) p := by
  rw [← f.bracket_action hp]
  exact (Atlas.bracket_action f.isOpen hp hu
    ((f.phase.smooth_L.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
    ((f.phase.smooth_Lbar.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))).symm

end Curvature.Optical.Negative
