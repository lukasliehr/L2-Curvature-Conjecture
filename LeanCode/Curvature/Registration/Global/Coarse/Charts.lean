import Curvature.Registration.Global.Coarse.Constants
import Curvature.Registration.Family.Leaves
import Curvature.Geometry.ExitLength
import Curvature.Harmonic.Buffer

/-!
# Distance comparisons in the two leaf charts

Lemma 120.23 (`st:global-maximal:coarse`). Express the graph lower
bound and the terminal upper bound for the unscaled metrics. The lower
bound controls exit along an arbitrary piecewise smooth path, and the
upper bound controls the straight segment of terminal labels.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Model)
open Atlas (coefficients)
open ScalarRegion (column)
local notation "S" => 𝓘(ℝ,X)

namespace FamilyGeometry
namespace Parametrization
variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold S ∞ N]
    {P : X → N} {D : Set X} (H : Parametrization P D)

def readout : OpenPartialHomeomorph N X := H.diffeo.toOpenPartialHomeomorph.symm

theorem readout_atlas : H.readout ∈ maximalAtlas S ∞ N :=
  (mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨H.inverse_smooth,H.smooth⟩

theorem readout_form (g : BilinearField S N) {x : X} (hx : x ∈ D) (v w : X) :
    coefficients H.readout g x v w = H.chart.form g x v w := by
  rw [MetricCoordinates.form_apply,H.chart_deriv hx]
  rfl

end Parametrization

variable {K v₀ : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    {R : UnitSlab true} {ψ : StripCap W R} (G : FamilyGeometry W F R ψ)

def readA := G.pastMap.parameter.readout
def readB := (G.terminalMap le_rfl).parameter.readout

theorem readA_atlas : G.readA ∈ maximalAtlas S ∞ (W.Original W.a) :=
  G.pastMap.parameter.readout_atlas

theorem readB_atlas : G.readB ∈ maximalAtlas S ∞ (W.Original W.b) :=
  (G.terminalMap le_rfl).parameter.readout_atlas

theorem graph_lower (x : X) (hx : x ∈ ball (0:X) F.Rm) (v : X) :
    (W.r / √F.Λ)^2 * ‖v‖^2 ≤ coefficients G.readA (W.g₀ W.a) x v v := by
  have ha := ball_subset_ball F.Rm_bounds.2.le hx
  have h := (G.comparison x (ball_subset_ball F.outer.le ha) v).1
  change F.Λ⁻¹ * ‖v‖^2 ≤ R.coordMetric (G.h x,x) (column (fderiv ℝ G.h x) v)
    (column (fderiv ℝ G.h x) v) at h
  rw [← G.form_a ha] at h
  change F.Λ⁻¹ * ‖v‖^2 ≤ (W.r^2)⁻¹ * G.chartA.form (W.g₀ W.a) x v v at h
  rw [div_pow,Real.sq_sqrt F.Λ_pos.le,div_eq_mul_inv,mul_assoc,readA,
    G.pastMap.parameter.readout_form _ ha]
  exact (le_inv_mul_iff₀ (sq_pos_of_pos W.scale)).mp h

theorem terminal_upper (x : X) (hx : x ∈ G.readB.target) (v : X) :
    coefficients G.readB (W.g₀ W.b) x v v ≤ (W.r * √F.Λ)^2 * ‖v‖^2 := by
  have ha : x ∈ ball (0:X) F.R₂ := hx
  have h := (G.slice_comparison (0,x) (G.domain_sub (G.cap_mem (mem_ball_zero_iff.mp ha))) v).2
  change R.coordMetric (0,x) (column 0 v) (column 0 v) ≤ F.Λ * ‖v‖^2 at h
  rw [← G.form_b ha] at h
  change (W.r^2)⁻¹ * G.chartB.form (W.g₀ W.b) x v v ≤ F.Λ * ‖v‖^2 at h
  rw [mul_pow,Real.sq_sqrt F.Λ_pos.le,mul_assoc,readB,
    (G.terminalMap le_rfl).parameter.readout_form _ ha]
  exact (inv_mul_le_iff₀ (sq_pos_of_pos W.scale)).mp h

theorem terminal_segment {x y : X} (hx : ‖x‖ < F.R₂) (hy : ‖y‖ < F.R₂) :
    (W.dev.space.slab.slice_metric W.b).edist (G.pb x) (G.pb y) ≤
      ENNReal.ofReal (W.r * √F.Λ * ‖y-x‖) := by
  have hs : ∀ t ∈ Icc (0:ℝ) 1, x + t • (y-x) ∈ G.readB.target :=
    fun _ ht => (convex_ball (0:X) F.R₂).add_smul_sub_mem
      (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy) ht
  have h := Harmonic.lifted_segment (W.dev.space.slab.slice_metric W.b) G.readB_atlas
    (sq_nonneg _) G.terminal_upper x (y-x) hs
  rw [show x+(y-x) = y by abel,Real.sqrt_sq (mul_nonneg W.scale.le (Real.sqrt_nonneg _))] at h
  exact h

end FamilyGeometry
end Curvature.Registration
