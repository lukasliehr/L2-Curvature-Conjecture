import Curvature.Optical.Negative.Frame

/-!
# Bracket of a generator with a local screen vector

For `st:fd109-2:outgoing-torsion`, keep the full projected derivative
of the local test vector. This term cancels against the derivative of
the covariant slot. No choice of frame with vanishing connection at
the test point is needed.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open Tensor (oneFormEquiv)

namespace ScreenField

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U W : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {p : M} {ho : IsOpen W} {hw : W ⊆ U} {X : TangentField E M}

theorem one_project {F : Tensor.Field E M 0 1} (hF : s.IsForm b F) (hp : p ∈ U)
    (x : TangentSpace 𝓘(ℝ,E) p) :
    oneFormEquiv _ (F p) ((s.fibre p).proj x) = oneFormEquiv _ (F p) x := by
  have he := s.projectForm_one F p
  rw [hF.2 p hp] at he
  exact DFunLike.congr_fun he.symm x

theorem derivative_one {F : Tensor.Field E M 0 1} (hp : p ∈ W) (hF : s.IsForm b F)
    (hX : (s.restrict ho hw).IsVector X) (Z : TangentField E M) :
    oneFormEquiv _ (s.derivative b Z F p) (X p) =
      act Z (fun q => oneFormEquiv _ (F q) (X q)) p -
        oneFormEquiv _ (F p) (s.vectorDerivative Z X p) := by
  have hx : X p ∈ (s.fibre p).plane := hX.2 p hp
  rw [derivative, s.projectForm_one, LinearMap.comp_apply, Screen.proj_eq _ hx,
    Tensor.covAlong_oneForm hg Z ho hp (regular_mono hF.1 hw) hX.1,
    vectorDerivative, project, s.one_project hF (hw hp)]

end ScreenField

namespace Negative
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}
    {W : Set (I × M)} {ho : IsOpen W} {hw : W ⊆ O}
    {X : TangentField (ℝ × E) (I × M)}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem L_bracket_screen (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X) :
    letI := tangent_finite A p
    mlieBracket A f.L X p = f.screen.vectorDerivative f.L X p -
      (f.screen.fibre p).sharpLeft (f.chi p) (X p) + oneFormEquiv _ (f.v p) (X p) • f.L p := by
  letI := tangent_finite A p
  let x : (f.screen.fibre p).plane := ⟨_,hX.2 p hp⟩
  have he : a.smooth.cov X f.L p = (f.screen.fibre p).sharpLeft (f.chi p) (X p) -
      oneFormEquiv _ (f.kappa p) (X p) • f.L p := f.screen_derivative_L (hw hp) x
  rw [← (a.smooth.isLeviCivitaOn ho).torsion (f.phase.smooth_L.mono hw) hX.1 p hp,
    f.L_derivative_screen hp hX, he, zetaBar, kappaBar, Pi.neg_apply, Pi.sub_apply,
    map_neg, map_sub, LinearMap.neg_apply, LinearMap.sub_apply, neg_smul, sub_smul]
  abel

theorem B_bracket_screen (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X) :
    letI := tangent_finite A p
    mlieBracket A f.B X p = f.screen.vectorDerivative f.B X p -
      (f.screen.fibre p).sharpLeft (f.chiBar p) (X p) +
      oneFormEquiv _ (f.xi p) (X p) • f.L p +
      (oneFormEquiv _ (f.zeta p) (X p) - oneFormEquiv _ (f.kappa p) (X p)) • f.B p := by
  letI := tangent_finite A p
  let x : (f.screen.fibre p).plane := ⟨_,hX.2 p hp⟩
  have he : a.smooth.cov X f.B p = (f.screen.fibre p).sharpLeft (f.chiBar p) (X p) +
      oneFormEquiv _ (f.kappa p) (X p) • f.B p := f.screen_derivative_B (hw hp) x
  rw [← (a.smooth.isLeviCivitaOn ho).torsion (f.phase.smooth_Lbar.mono hw) hX.1 p hp,
    f.B_derivative_screen hp hX, he, sub_smul]
  abel

end Negative
end Curvature.Optical
