import Curvature.Measure.Coarea.NullSetting.Product

/-!
# Agreement of the two optical conventions

For st:coarea:null-setting, a zero-shift optical input with the positive
sign recovers the fields of st:geometry:optical-def on the very same
manifold. No time extension is made.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NormalFoliation

theorem scalar_of_boundaryless {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [ChartedSpace H M] [IsManifold I ∞ M]
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ,ℝ) ∞ u) :
    SmoothScalar I u := by
  intro p a hp
  exact ⟨u ∘ (extChartAt I a).symm, (extChartAt I a).target,
    isOpen_extChartAt_target a, (extChartAt I a).map_source hp,
    contMDiffOn_iff_contDiffOn.mp (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm _)),
    fun z hz _ => congrArg u ((extChartAt I a).left_inv hz)⟩

namespace ZeroShift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {u : I × M → ℝ}
    {hi : (I : Set ℝ).Nonempty}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

abbrev Setting (a : Data (E := E) I M) (hi : (I : Set ℝ).Nonempty) (u : I × M → ℝ) :=
  NullSetting (V := E) A a.metric (domain a hi) clock (fun _ => M) (fun r x => (r,x)) u

theorem setting (a : Data (E := E) I M) (hi : (I : Set ℝ).Nonempty)
    (hd : finrank ℝ E = 3) (hu : ContMDiff A 𝓘(ℝ,ℝ) ∞ u)
    (hr : ∀ p, sliceGradient A a.metric clock u p ≠ 0) : Setting a hi u :=
  ⟨slab a hi hd, smooth_clock, scalar_of_boundaryless hu, hr⟩

variable (h : Setting a hi u)

def phase (ho : h.Optical) : Optical.Phase a univ where
  dimension := h.dimension.symm ▸ (by decide : 3 ≤ 4)
  isOpen := isOpen_univ
  u := u
  smooth := (scalar_contMDiff h.smooth_u).contMDiffOn
  null p _ := (h.optical_iff.mp ho p).1
  regular p _ := (h.optical_iff.mp ho p).2.1
  positive p _ := by
    have H := (h.optical_iff.mp ho p).2.2
    rw [NullSetting.Tu, normal_eq] at H
    exact H

theorem phase_b (ho : h.Optical) : (phase h ho).b = h.b := by
  funext p
  rw [h.optical_b ho, NullSetting.Tu, normal_eq]
  rfl

theorem phase_N (ho : h.Optical) : (phase h ho).N = h.N := by
  funext p
  change -(phase h ho).b p • (gradient A a.metric u p + act a.T u p • a.T p) =
    -h.b p • sliceGradient A a.metric clock u p
  rw [phase_b, product_gradient]

theorem phase_L (ho : h.Optical) : (phase h ho).L = h.L := by
  funext p
  change a.T p + (phase h ho).N p = Curvature.normal A a.metric clock p + h.N p
  rw [normal_eq, phase_N]

theorem phase_screen (ho : h.Optical) (p : I × M) :
    (phase h ho).screen.fibre p = h.screen p := by
  change Optical.Screen.mk (a.smooth.flat p) (a.T p) ((phase h ho).N p) =
    Optical.Screen.mk (a.smooth.flat p) (Curvature.normal A a.metric clock p) (h.N p)
  rw [normal_eq,phase_N]

theorem phase_chi (ho : h.Optical) (p : I × M) : (phase h ho).chi p = h.chi p := by
  letI := tangent_finite A p
  change ((phase h ho).screen.fibre p).projectForm 2 (Tensor.ofBilinear
    ((a.metric p).comp (a.smooth.vectorDerivative (phase h ho).L p)).toBilinForm) = _
  rw [phase_screen, phase_L]
  rfl

theorem phase_tau (ho : h.Optical) (p : I × M) : (phase h ho).tau p = h.tau p := by
  letI := tangent_finite A p
  rw [Optical.Phase.tau, Optical.ScreenField.trace_eq, phase_screen,
    phase_chi, NullSetting.tau]

end ZeroShift
end Curvature.Coarea
