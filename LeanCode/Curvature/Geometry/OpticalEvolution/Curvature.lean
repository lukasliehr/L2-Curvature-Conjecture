import Curvature.Geometry.OpticalEvolution.Projected

/-!
# Curvature contribution to the projected evolution

The curvature convention lowers the output into the third slot.
Pairing the mixed operator with the last screen vector therefore
requires one interchange of the last two slots.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

variable {W : Set (I × M)} {X Y : TangentField (ℝ × E) (I × M)}

theorem acceleration_pair (hp : p ∈ U) (X : TangentField (ℝ × E) (I × M))
    (hx : X p ∈ (f.screen.fibre p).plane) {y : TangentSpace A p}
    (hy : y ∈ (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov X (a.smooth.cov f.L f.L) p) y =
      -f.d p * bilinear (f.chi p) (X p) y := by
  letI := tangent_finite A p
  have he : ∀ᶠ q in 𝓝 p, a.smooth.cov f.L f.L q = ((fun z => -f.d z) • f.L) q :=
    (f.isOpen.eventually_mem hp).mono fun _ hq => f.generator_self hq
  rw [a.smooth.cov_congr (X := X) rfl he,a.smooth.cov_leibniz X
    ((f.smooth_L.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
    ((f.smooth_d.neg.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)),
    map_add,add_apply,map_smul,smul_apply,f.screen_L hy,smul_zero,zero_add,
    map_smul,smul_apply,smul_eq_mul,f.chi_apply,Screen.proj_eq _ hx,Screen.proj_eq _ hy]
  rfl

theorem evolution_pair (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : (f.screen.restrict ho hw).IsVector X) {y : TangentSpace A p}
    (hy : y ∈ (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov f.L (a.smooth.cov X f.L) p) y -
        bilinear (f.chi p) (f.screen.vectorDerivative f.L X p) y =
      -bilinear (f.chiSquare p) (X p) y - f.d p * bilinear (f.chi p) (X p) y -
        bilinear (f.alpha p) (X p) y := by
  letI := tangent_finite A p
  have hx : X p ∈ (f.screen.fibre p).plane := hX.2 p hp
  have hl := f.smooth_L.mono hw
  have hh := f.alpha_apply p (X p) y
  rw [Screen.proj_eq _ hx,Screen.proj_eq _ hy,a.smooth.four_swap_last,
    a.smooth.lower_mixed,a.smooth.mixed_eq_commutator ho hl hX.1 hl hp,
    map_sub,sub_apply,map_sub,sub_apply,f.acceleration_pair (hw hp) X hx hy,
    f.bracket_pair ho hw hp hX hy] at hh
  rw [hh]
  ring

theorem chi_pair (p : I × M) (X : TangentField (ℝ × E) (I × M))
    (hx : X p ∈ (f.screen.fibre p).plane) {y : TangentSpace A p}
    (hy : y ∈ (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.chi p) (X p) y = a.metric p (a.smooth.cov X f.L p) y := by
  letI := tangent_finite A p
  rw [f.chi_apply,Screen.proj_eq _ hx,Screen.proj_eq _ hy]
  rfl

theorem chi_second_slot (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : (f.screen.restrict ho hw).IsVector X) (hY : (f.screen.restrict ho hw).IsVector Y) :
    letI := tangent_finite A p
    bilinear (f.chi p) (X p) (f.screen.vectorDerivative f.L Y p) =
      a.metric p (a.smooth.cov X f.L p) (a.smooth.cov f.L Y p) := by
  letI := tangent_finite A p
  have hy : f.screen.vectorDerivative f.L Y p ∈ (f.screen.fibre p).plane :=
    (f.screen.validAt (hw hp)).proj_mem _
  rw [f.chi_pair p X (hX.2 p hp) hy, ScreenField.vectorDerivative,ScreenField.project,
    f.proj_perp (hw hp) _ (f.cov_screen_perp ho hw hp hY),map_add,map_smul]
  have h : a.metric p (a.smooth.cov X f.L p) (f.L p) = 0 := f.generator_D_null (hw hp) (X p)
  rw [h,smul_zero,add_zero]

end Curvature.Optical.Phase
