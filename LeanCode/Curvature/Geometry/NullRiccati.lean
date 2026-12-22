import Curvature.Geometry.NullRiccati.Algebra
import Curvature.Geometry.OpticalEvolution
import Curvature.Geometry.OpticalTrace
import Curvature.Geometry.OpticalCurvature
import Curvature.Geometry.OpticalWave

/-!
# Null Riccati and Raychaudhuri equations

Proposition `sc:geometry:null-riccati`. The general trace retains
the Ricci term. The vacuum equations only need the vanishing
of this contraction at the point, in spacetime dimension four.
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
set_option maxHeartbeats 500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ (ℝ × E))

theorem tau_derivative (hp : p ∈ U) :
    act f.L f.tau p = -f.screen.normSq f.chi p - f.d p * f.tau p -
      a.smooth.ricciValue p (f.L p) (f.L p) := by
  letI := tangent_finite A p
  let c := finBasis ℝ (ℝ × E)
  have hs : (f.screen.fibre p).trace (f.chiSquare p) = f.screen.normSq f.chi p :=
    Screen.trace_square (f.screen.validAt hp) (f.chi p) (f.chi_symm hp)
  rw [tau,f.screen.act_trace (f.isForm_chi c) hp,f.screen.trace_eq,f.evolution c hp,
    Screen.trace_terms,hs,← f.alpha_trace hp,f.screen.trace_eq,f.screen.trace_eq]

theorem null_riccati (hp : p ∈ U) :
    a.smooth.cov f.L f.L p = -f.d p • f.L p ∧
    act f.L f.b p = -f.b p * f.d p ∧
    f.screen.derivative b f.L f.chi p = -f.chiSquare p - f.d p • f.chi p - f.alpha p ∧
    f.screen.trace f.alpha p = a.smooth.ricciValue p (f.L p) (f.L p) ∧
    act f.L f.tau p = -f.screen.normSq f.chi p - f.d p * f.tau p -
      a.smooth.ricciValue p (f.L p) (f.L p) ∧
    a.smooth.wave f.u p = -(f.b p)⁻¹ * f.tau p :=
  ⟨f.generator_self hp,f.generator_b hp,f.evolution b hp,f.alpha_trace hp,
    f.tau_derivative hp,f.wave hp⟩

theorem dimension_four (hp : p ∈ U) (hd : finrank ℝ (ℝ × E) = 4) :
    f.screen.normSq f.chi p = 1/2 * (f.tau p)^2 + f.screen.normSq f.chiHat p ∧
    (letI := tangent_finite A p
     (f.screen.fibre p).traceFree (f.chiSquare p) = f.tau p • f.chiHat p) := by
  letI := tangent_finite A p
  have hn := (tangent_finrank (I := A) p).trans hd
  rw [chiHat,f.screen.traceFree_eq]
  have h := Screen.two_screen (f.screen.validAt hp) hn (f.chi p)
  unfold ScreenField.normSq ScreenField.pair ScreenField.projectForm
  rw [f.screen.traceFree_eq]
  exact h

theorem raychaudhuri (hp : p ∈ U) (hd : finrank ℝ (ℝ × E) = 4)
    (hr : a.smooth.ricciValue p (f.L p) (f.L p) = 0) :
    act f.L f.tau p + 1/2 * (f.tau p)^2 = -f.screen.normSq f.chiHat p - f.d p * f.tau p ∧
    f.screen.derivative b f.L f.chiHat p + f.tau p • f.chiHat p =
      -f.d p • f.chiHat p - f.alpha p := by
  letI := tangent_finite A p
  obtain ⟨hs,ht⟩ := f.dimension_four hp hd
  constructor
  · rw [f.tau_derivative hp,hr,hs]
    ring
  have hz : (f.screen.fibre p).traceFree (f.alpha p) = f.alpha p :=
    Screen.tf_zero ((f.isForm_alpha b).2 p hp) ((f.alpha_trace hp).trans hr)
  have he : f.screen.derivative b f.L f.chiHat p =
      (f.screen.fibre p).traceFree (f.screen.derivative b f.L f.chi p) :=
    (f.screen.derivative_traceFree (f.isForm_chi b) hp f.L).trans (f.screen.traceFree_eq _ p)
  rw [he,f.evolution b hp,Screen.tf_terms,hz,ht,
    show (f.screen.fibre p).traceFree (f.chi p) = f.chiHat p from (f.screen.traceFree_eq _ p).symm]
  have hneg : (-f.d p) • f.chiHat p = -(f.d p • f.chiHat p) := neg_smul (f.d p) (f.chiHat p)
  rw [hneg]
  abel

end Curvature.Optical.Phase
