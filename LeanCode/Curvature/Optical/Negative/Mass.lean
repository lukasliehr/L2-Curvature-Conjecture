import Curvature.Optical.Negative.Incoming.Trace
import Curvature.Optical.Negative.Evolution

/-!
# Mass transport in the signed normalization

Lemma 75.45 (`st:fd109-2:mass-identity`). Differentiate the squared
screen norm by metricity before substituting the signed Riccati
equation and the corrected lapse balance.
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
set_option maxHeartbeats 550000

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem scalar_sub (Z : TangentField (ℝ × E) (I × M)) (ho : IsOpen O) (hp : p ∈ O)
    {u v : I × M → ℝ} (hu : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ u O)
    (hv : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ v O) :
    act Z (u - v) p = act Z u p - act Z v p := by
  have du := (hu.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have dv := (hv.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  exact DFunLike.congr_fun (mvfderiv_sub du dv) (Z p)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem scalar_mul (Z : TangentField (ℝ × E) (I × M)) (ho : IsOpen O) (hp : p ∈ O)
    {u v : I × M → ℝ} (hu : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ u O)
    (hv : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ v O) :
    act Z (u * v) p = u p * act Z v p + v p * act Z u p := by
  have du := (hu.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have dv := (hv.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  exact DFunLike.congr_fun (mvfderiv_mul du dv) (Z p)

theorem B_Ltau (hp : p ∈ O) :
    act f.B (act f.L f.tau) p = -(f.tau p + f.d p) * act f.B f.tau p -
      2 * f.screen.pair f.chiHat (f.screen.derivative b f.B f.chiHat) p -
      act f.B f.d p * f.tau p := by
  let c := fun _ : I × M => (-1/2:ℝ)
  let z := f.screen.normSq f.chiHat
  have he : act f.L f.tau =ᶠ[𝓝 p] c * (f.tau * f.tau) - z - f.d * f.tau := by
    filter_upwards [f.isOpen.eventually_mem hp] with x hx
    rw [(f.signed_riccati b hx).2]
    simp only [c, z, Pi.sub_apply, Pi.mul_apply]
    ring
  have hc : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ c O := contMDiffOn_const
  have hτ : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ f.tau O := f.phase.smooth_tau
  have hF := f.phase.isForm_chiHat b
  have hz : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ z O := f.screen.smooth_pairing hF.1 hF.1
  have hh : act f.B (act f.L f.tau) p =
      act f.B (c * (f.tau * f.tau) - z - f.d * f.tau) p :=
    DFunLike.congr_fun (he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))) (f.B p)
  have hc₀ : act f.B c p = 0 := by simp only [act, c, mvfderiv_const, zero_apply]
  rw [hh, scalar_sub (u := c * (f.tau * f.tau) - z) _ f.isOpen hp ((hc.mul (hτ.mul hτ)).sub hz) (f.phase.smooth_d.mul hτ),
    scalar_mul _ f.isOpen hp f.phase.smooth_d hτ, scalar_sub _ f.isOpen hp (hc.mul (hτ.mul hτ)) hz,
    scalar_mul _ f.isOpen hp hc (hτ.mul hτ), hc₀, mul_zero,
    scalar_mul _ f.isOpen hp hτ hτ]
  unfold z
  rw [f.screen.tensor_norm hF hp, f.screen.pair_symm hp]
  dsimp only [c]
  ring

theorem mass_transport (hp : p ∈ O) :
    act f.L f.mu p + f.tau p * f.mu p =
      2 * f.screen.pair (f.zetaBar - f.zeta) (f.screen.dP f.tau) p -
      2 * f.screen.pair f.chiHat (f.screen.derivative b f.B f.chiHat) p +
      2 * f.nu p * f.screenNorm f.chiHat p ^ 2 -
      f.tau p * (2 * f.rho p + f.quadratic p) := by
  have hτ := f.phase.smooth_tau
  have hb := smooth_action a.smooth f.isOpen f.phase.smooth_Lbar hτ
  have hc := f.scalar_commutator hp (hτ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  rw [mu, scalar_sub _ f.isOpen hp hb (f.smooth_nu.mul hτ), scalar_mul _ f.isOpen hp f.smooth_nu hτ,
    Pi.sub_apply, Pi.mul_apply, f.chiHat_sq hp, ← f.lapse_balance hp]
  rw [f.B_Ltau b hp, (f.signed_riccati b hp).2] at hc
  rw [(f.signed_riccati b hp).2]
  linarith only [hc]

end Curvature.Optical.Negative
