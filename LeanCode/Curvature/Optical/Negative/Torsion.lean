import Curvature.Optical.Negative.Torsion.Connection

/-!
# Outgoing torsion transport

Lemma 75.41 (`st:fd109-2:outgoing-torsion`). The bracket acting on
log b gives exactly the opposite two scalar terms to the curvature
commutator for κ. The equality is between the projected extensions.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open Tensor (oneFormEquiv)

namespace ScreenField

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {p : M} {r : ℕ} {F G : Tensor.Field E M 0 r}

theorem derivative_add (hp : p ∈ U) (hF : s.IsForm b F) (hG : s.IsForm b G)
    (Z : TangentField E M) :
    s.derivative b Z (F + G) p = s.derivative b Z F p + s.derivative b Z G p := by
  letI := tangent_finite 𝓘(ℝ,E) p
  unfold derivative projectForm
  rw [Tensor.covAlong_add hg Z s.isOpen hp hF.1 hG.1, map_add]

end ScreenField

namespace Negative
open NormalFoliation

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}
    {W : Set (I × M)} {ho : IsOpen W} {hw : W ⊆ O}
    {X : TangentField (ℝ × E) (I × M)}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable (b : Basis ι ℝ (ℝ × E))

theorem L_dP (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X)
    {u : I × M → ℝ} (hu : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ u O) :
    letI := tangent_finite A p
    oneFormEquiv _ (f.screen.derivative b f.L (f.screen.dP u) p) (X p) =
      act X (act f.L u) p - oneFormEquiv _ (f.screen.dP u p)
        ((f.screen.fibre p).sharpLeft (f.chi p) (X p)) +
      oneFormEquiv _ (f.v p) (X p) * act f.L u p := by
  letI := tangent_finite A p
  have he : (fun q => oneFormEquiv _ (f.screen.dP u q) (X q)) =ᶠ[𝓝 p] act X u :=
    (ho.eventually_mem hp).mono fun _ hq => f.screen.dP_on u ⟨_,hX.2 _ hq⟩
  have hd : act f.L (fun q => oneFormEquiv _ (f.screen.dP u q) (X q)) p =
      act f.L (act X u) p :=
    DFunLike.congr_fun (he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))) (f.L p)
  have hc : mvfderiv A u p (mlieBracket A f.L X p) = act f.L (act X u) p - act X (act f.L u) p :=
    Atlas.bracket_action ho hp ((hu.mono hw).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      ((f.phase.smooth_L.contMDiffAt (f.isOpen.mem_nhds (hw hp))).mdifferentiableAt (by simp))
      ((hX.1.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  have hm : f.screen.vectorDerivative f.L X p ∈ (f.screen.fibre p).plane :=
    (f.screen.validAt (hw hp)).proj_mem _
  rw [f.L_bracket_screen hp hX, map_add, map_sub, map_smul, smul_eq_mul] at hc
  rw [f.screen.derivative_one hp (f.screen.isForm_dP b hu) hX, hd, f.screen.dP_apply,
    Screen.proj_eq _ hm, f.screen.dP_apply,
    Screen.proj_eq _ ((f.screen.validAt (hw hp)).sharpLeft_mem _ _)]
  change _ = _ - _ + _ * mvfderiv A u p (f.L p)
  linarith only [hc]

theorem L_log_b (hp : p ∈ O) : act f.L (Real.log ∘ f.b) p = -f.d p := by
  rw [act, f.log_b_derivative hp]
  exact f.phase.normalized hp

theorem outgoing_torsion_apply (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X) :
    oneFormEquiv _ (f.screen.derivative b f.L f.zeta p) (X p) =
      -oneFormEquiv _ (f.beta p) (X p) -
        oneFormEquiv _ (f.screen.dot f.chi (f.zeta - f.zetaBar) p) (X p) := by
  letI := tangent_finite A p
  have he : act f.L (Real.log ∘ f.b) =ᶠ[𝓝 p] -f.d :=
    (f.isOpen.eventually_mem (hw hp)).mono fun _ hq => f.L_log_b hq
  have hd : act X (act f.L (Real.log ∘ f.b)) p = -act X f.d p := by
    refine (DFunLike.congr_fun (he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))) (X p)).trans ?_
    change mvfderiv A (-f.d) p _ = _
    rw [mvfderiv_neg, neg_apply, act]
  rw [f.screen.dot_dual (hw hp) _ _ ⟨_,hX.2 p hp⟩, zeta,
    f.screen.derivative_add (hw hp) (f.isForm_kappa b) (f.screen.isForm_dP b f.smooth_log_b),
    map_add, LinearMap.add_apply, f.L_kappa b hp hX, f.L_dP b hp hX f.smooth_log_b,
    hd, f.L_log_b (hw hp)]
  simp only [Pi.sub_apply, Pi.add_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

theorem outgoing_torsion (hp : p ∈ O) :
    f.screen.derivative b f.L f.zeta p =
      -f.beta p - f.screen.dot f.chi (f.zeta - f.zetaBar) p := by
  have hD := f.screen.isForm_derivative f.phase.smooth_L (f.isForm_zeta b)
  have hC := f.screen.isForm_dot (f.phase.isForm_chi b) ((f.isForm_zeta b).sub (f.isForm_zetaBar b))
  apply (oneFormEquiv _).injective
  ext x
  obtain ⟨W,ho,hw,X,hp',hX,he⟩ := f.screen.local_extension hp ((f.screen.validAt hp).project x)
  have hh := f.outgoing_torsion_apply b hp' hX
  rw [he, Screen.Valid.project_coe, f.screen.one_project hD hp,
    f.screen.one_project (f.isForm_beta b) hp, f.screen.one_project hC hp] at hh
  rw [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply]
  exact hh

end Negative
end Curvature.Optical
