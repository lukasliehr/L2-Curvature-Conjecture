import Curvature.Optical.Negative.Torsion.Covector
import Curvature.Geometry.GeometricCurvature

/-!
# Curvature in the outgoing torsion equation

Lemma `st:fd109-2:outgoing-torsion`. The two terms containing
dκ(X) as a scalar product cancel between the covariant derivatives
in the commutator. The remaining κ applied to the projected derivative
of X is precisely the correction in the screen derivative of κ.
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
    {X : TangentField (ℝ × E) (I × M)}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem derivative_L_B_pair (hp : p ∈ O) (x : TangentSpace A p)
    (hx : x ∈ (f.screen.fibre p).plane) :
    a.metric p (a.smooth.vectorDerivative f.L p x) (f.B p) =
      2 * oneFormEquiv _ (f.kappa p) x := by
  letI := tangent_finite A p
  let y : (f.screen.fibre p).plane :=
    ⟨_,(f.screen.validAt hp).sharpLeft_mem (f.chi p) x⟩
  rw [f.screen_derivative_L hp ⟨x,hx⟩, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
    f.phase.generator_opposite hp, a.metric_symm, f.B_screen y]
  ring

theorem derivative_LL_B_pair (hp : p ∈ O) (X : TangentField (ℝ × E) (I × M))
    (hx : X p ∈ (f.screen.fibre p).plane) :
    a.metric p (a.smooth.cov X (a.smooth.cov f.L f.L) p) (f.B p) =
      2 * act X f.d p - 2 * f.d p * oneFormEquiv _ (f.kappa p) (X p) := by
  have he : ∀ᶠ q in 𝓝 p, a.smooth.cov f.L f.L q = ((-f.d) • f.L) q :=
    (f.isOpen.eventually_mem hp).mono fun _ hq => f.L_derivative_L hq
  rw [a.smooth.cov_congr (X := X) rfl he, a.smooth.cov_leibniz (f := -f.d) X
    ((f.phase.smooth_L.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
    ((f.phase.smooth_d.neg.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)),
    map_add, add_apply, map_smul, smul_apply, smul_eq_mul, f.phase.generator_opposite hp,
    map_smul, smul_apply, smul_eq_mul, SmoothMetric.cov, f.derivative_L_B_pair hp _ hx,
    act, mvfderiv_neg, neg_apply, Pi.neg_apply, act]
  ring

private theorem kappa_smooth_test (hX : (f.screen.restrict ho hw).IsVector X) :
    ContMDiffOn A 𝓘(ℝ,ℝ) ∞ (fun q => oneFormEquiv _ (f.kappa q) (X q)) W := by
  refine (smooth_value (X := fun _ => X) ho
    (regular_mono (f.isForm_kappa (finBasis ℝ _)).1 hw) (fun _ => hX.1)).congr ?_
  intro q _
  letI := tangent_finite A q
  exact (value_one (f.kappa q) (fun _ => X q)).symm

private theorem derivative_LX_B_pair (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov f.L (a.smooth.cov X f.L) p) (f.B p) =
      2 * act f.L (fun q => oneFormEquiv _ (f.kappa q) (X q)) p -
        2 * oneFormEquiv _ (f.zetaBar p) ((f.screen.fibre p).sharpLeft (f.chi p) (X p)) -
        2 * f.d p * oneFormEquiv _ (f.kappa p) (X p) := by
  letI := tangent_finite A p
  let u := fun q => oneFormEquiv _ (f.kappa q) (X q)
  let x : (f.screen.fibre p).plane := ⟨_,hX.2 p hp⟩
  let y : (f.screen.fibre p).plane := ⟨_,f.screen.sharp_mem (hw hp) f.zetaBar⟩
  have hs : a.metric p (a.smooth.cov X f.L p) (f.screen.sharp f.zetaBar p) =
      oneFormEquiv _ (f.zetaBar p) ((f.screen.fibre p).sharpLeft (f.chi p) (X p)) := by
    rw [← f.screen.dot_dual (hw hp) _ _ x, f.screen.dot_apply, f.phase.chi_apply,
      Screen.proj_eq _ x.property, Screen.proj_eq _ y.property]
    rfl
  have he : (fun q => a.metric q (a.smooth.cov X f.L q) (f.B q)) =ᶠ[𝓝 p] (2 : ℝ) • u :=
    (ho.eventually_mem hp).mono fun q hq => f.derivative_L_B_pair (hw hq) _ (hX.2 q hq)
  have hc : act f.L (fun q => a.metric q (a.smooth.cov X f.L q) (f.B q)) p = 2 * act f.L u p := by
    refine (DFunLike.congr_fun (he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))) (f.L p)).trans ?_
    change mvfderiv A ((fun _ => (2 : ℝ)) * u) p (f.L p) = _
    rw [mvfderiv_mul mdifferentiableAt_const
      (((f.kappa_smooth_test hX).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)),
      mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul]
    rfl
  have hk : a.metric p (a.smooth.cov X f.L p) (f.B p) =
      2 * oneFormEquiv _ (f.kappa p) (X p) := he.eq_of_nhds
  rw [(a.smooth.isLeviCivitaOn ho).compatible (f.phase.smooth_L.mono hw)
    (a.smooth.cov_smooth ho hX.1 (f.phase.smooth_L.mono hw)) (f.phase.smooth_Lbar.mono hw) p hp,
    f.L_derivative_B (hw hp), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hs, hk] at hc
  change _ = 2 * act f.L u p - _ - _
  linarith only [hc]

private theorem derivative_bracket_B_pair (hp : p ∈ W)
    (hX : (f.screen.restrict ho hw).IsVector X) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov (mlieBracket A f.L X) f.L p) (f.B p) =
      2 * oneFormEquiv _ (f.kappa p) (f.screen.vectorDerivative f.L X p) -
        2 * oneFormEquiv _ (f.kappa p) ((f.screen.fibre p).sharpLeft (f.chi p) (X p)) +
        2 * f.d p * oneFormEquiv _ (f.v p) (X p) := by
  letI := tangent_finite A p
  have hv : f.screen.vectorDerivative f.L X p ∈ (f.screen.fibre p).plane :=
    (f.screen.validAt (hw hp)).proj_mem _
  have hL : a.smooth.vectorDerivative f.L p (f.L p) = (-f.d p) • f.L p :=
    f.L_derivative_L (hw hp)
  rw [SmoothMetric.cov, f.L_bracket_screen hp hX, map_add, map_sub, map_smul, map_add,
    add_apply, map_sub, sub_apply, f.derivative_L_B_pair (hw hp) _ hv,
    f.derivative_L_B_pair (hw hp) _ ((f.screen.validAt (hw hp)).sharpLeft_mem _ _),
    hL, map_smul, smul_apply, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
    f.phase.generator_opposite (hw hp)]
  ring

theorem L_kappa (b : Basis ι ℝ (ℝ × E)) (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X) :
    letI := tangent_finite A p
    oneFormEquiv _ (f.screen.derivative b f.L f.kappa p) (X p) =
      -oneFormEquiv _ (f.beta p) (X p) + act X f.d p -
        oneFormEquiv _ (f.kappa p - f.zetaBar p) ((f.screen.fibre p).sharpLeft (f.chi p) (X p)) +
        f.d p * oneFormEquiv _ (f.v p) (X p) := by
  letI := tangent_finite A p
  rw [f.screen.derivative_one hp (f.isForm_kappa b) hX, f.beta_apply ⟨_,hX.2 p hp⟩,
    a.smooth.four_swap_first, a.smooth.lower_mixed,
    a.smooth.mixed_eq_commutator ho (f.phase.smooth_L.mono hw) hX.1 (f.phase.smooth_L.mono hw) hp,
    map_sub, sub_apply, map_sub, sub_apply, f.derivative_LX_B_pair hp hX,
    f.derivative_LL_B_pair (hw hp) X (hX.2 p hp), f.derivative_bracket_B_pair hp hX,
    map_sub, LinearMap.sub_apply]
  ring

end Curvature.Optical.Negative
