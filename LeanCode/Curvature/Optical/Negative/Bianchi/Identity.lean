import Curvature.Optical.Negative.Bianchi.Derivative

/-!
# Outgoing derivative of the incoming curvature covector

Lemma 73.7 (`st:mainresultpres:retained-null:bianchi`). The component
identity in a frame normal at one point gives equality of the canonical
projected extensions. Both versions use the same signed fields.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open Tensor (oneFormEquiv)

namespace ScreenField

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} {s : ScreenField hg U}
    {p : M} {r : ℕ}

theorem IsForm.smul {F : Tensor.Field E M 0 r} (hF : s.IsForm b F) {u : M → ℝ}
    (hu : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u U) : s.IsForm b (u • F) := by
  refine ⟨?_,fun p hp => ?_⟩
  · apply regular_of_values b s.isOpen
    intro W ho hw X hX
    refine ((hu.mono hw).mul (smooth_value ho (regular_mono hF.1 hw) hX)).congr ?_
    intro p _
    simp only [Pi.smul_apply', Pi.mul_apply, value, map_smul, smul_eq_mul]
  · letI := tangent_finite 𝓘(ℝ,E) p
    change (s.fibre p).projectForm r (u p • F p) = u p • F p
    rw [map_smul]
    exact congrArg (u p • ·) (hF.2 p hp)

theorem one_ext {F G : Tensor.Field E M 0 1} (hF : s.IsForm b F) (hG : s.IsForm b G)
    (hp : p ∈ U) (e : Basis κ ℝ (s.fibre p).plane)
    (he : ∀ i, oneFormEquiv _ (F p) (e i).val = oneFormEquiv _ (G p) (e i).val) : F p = G p := by
  have hh : (oneFormEquiv _ (F p)).comp (s.fibre p).plane.subtype =
      (oneFormEquiv _ (G p)).comp (s.fibre p).plane.subtype := e.ext he
  apply (oneFormEquiv _).injective
  ext x
  rw [← s.one_project hF hp, ← s.one_project hG hp]
  exact DFunLike.congr_fun hh ((s.validAt hp).project x)

end ScreenField

namespace Negative
open NormalFoliation Bianchi

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) (o : f.Oriented) (b : Basis ι ℝ (ℝ × E)) {p : I × M}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem isForm_bianchiError : f.screen.IsForm b (f.bianchiError o) := by
  have h₁ := (f.isForm_betaBar b).smul (f.phase.smooth_d.sub f.phase.smooth_tau)
  have h₂ := (f.screen.isForm_dot (f.isForm_chiBarHat b) (f.isForm_beta b)).smul
    (contMDiffOn_const (c := (2:ℝ)))
  have h₃ := (f.isForm_zetaBar b).smul ((contMDiffOn_const (c := (3:ℝ))).mul f.smooth_rho)
  have h₄ := (f.isForm_star o (f.isForm_zetaBar b)).smul
    ((contMDiffOn_const (c := (3:ℝ))).mul (f.smooth_sigmaField o))
  exact ((h₁.add h₂).sub h₃).add h₄

theorem bianchi_transport (hp : p ∈ O) :
    f.screen.derivative b f.L f.betaBar p = -f.screen.dP f.rho p +
      f.star o (f.screen.dP (f.sigmaField o)) p + f.bianchiError o p := by
  obtain ⟨F⟩ := Frame.exists_frame f o hp
  have hd := f.screen.isForm_derivative f.phase.smooth_L (f.isForm_betaBar b)
  have hr := (f.screen.isForm_dP b f.smooth_rho).neg
  have hs := f.isForm_star o (f.screen.isForm_dP b (f.smooth_sigmaField o))
  refine ScreenField.one_ext hd ((hr.add hs).add (f.isForm_bianchiError o b)) hp (F.basis F.mem) ?_
  intro i
  rw [F.basis_val]
  simp only [Pi.add_apply, Pi.neg_apply, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
  exact F.transport b i

private theorem rearrange {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x u v w z : V) (d t : ℝ) :
    x + ((d-t) • u + v - w + z) + t • u = x + v + d • u - w + z := by
  rw [sub_smul]
  abel

theorem bianchi_outgoing (hp : p ∈ O) :
    f.screen.derivative b f.L f.betaBar p + f.tau p • f.betaBar p =
      -f.screen.dP f.rho p + f.star o (f.screen.dP (f.sigmaField o)) p +
        (2 : ℝ) • f.screen.dot f.chiBarHat f.beta p + f.d p • f.betaBar p -
        (3 * f.rho p) • f.zetaBar p + (3 * f.sigmaField o p) • f.star o f.zetaBar p := by
  rw [f.bianchi_transport o b hp]
  exact rearrange (-f.screen.dP f.rho p + f.star o (f.screen.dP (f.sigmaField o)) p)
    (f.betaBar p) ((2 : ℝ) • f.screen.dot f.chiBarHat f.beta p)
    ((3 * f.rho p) • f.zetaBar p) ((3 * f.sigmaField o p) • f.star o f.zetaBar p)
    (f.d p) (f.tau p)

end Negative
end Curvature.Optical
