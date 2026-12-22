import Curvature.Initial.PhysicalSeed.Optical
import Curvature.Initial.SelectedAngular.Global
import Curvature.Initial.Strip.Data
import Curvature.Initial.SignedChart.Linear
import Curvature.Initial.SeedChart.Flat

/-!
# The exact zero-size metric and phase, including their first and second jets
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalSeed
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign p q c)
open Optical (Dx Dxx phaseMap PhaseSpace)
open Optical.NormalData (ChartBounds signed signs plus minus column column_apply column_norm)
open RicciCoordinates (form field)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {g h : Field} {u : Seed} {K : ℝ} {w : Sphere} {x : Space}

open Inversion (flat flat_smooth_phase)
open SelectedAngular (globalSize roundSize mixed mixedSize secondSize hessian)
open Optical.PreparedInitial (M₀)

theorem zero_data {a : Extension.Classical.Choices} {A : Extension.Classical.Setup a}
    {p₀ : Annulus.Parameters A} {D : Annulus.CutoffInput p₀}
    {C : ℝ} {T : ℕ → ℝ} (hd : Annulus.Defects.Conclusion D C T)
    (hz : D.d.η.toReal = 0) :
    D.h = (fun _ => 1) ∧ D.g = (fun _ => 1) ∧ D.k = (fun _ => 0) := by
  refine ⟨?_,Strip.zero hd hz⟩
  have hh := hd.low
  rw [hz,mul_zero] at hh
  have he : Annulus.Preparation.sup D.h ≤ ENNReal.ofReal 0 :=
    (le_self_add.trans (le_self_add.trans le_self_add)).trans hh
  exact funext fun x => sub_eq_zero.mp (norm_le_zero_iff.mp
    (Annulus.Preparation.sup_bound hd.smooth.1 le_rfl he x))

theorem flat_hessian : M₀ flat = 0 :=
  Optical.PreparedInitial.empty (fun _ _ _ => rfl)

theorem flat_signed (σ : Sign) : p flat σ = flat := by
  rcases signs σ with rfl|rfl
  · exact Optical.NormalData.signed_plus _
  funext z
  rw [p,Optical.NormalData.signed_minus]
  change -⟪z.1,-z.2.val⟫ = _
  rw [inner_neg_right,neg_neg]
  rfl

theorem flat_map (σ : Sign) (w : Sphere) (x : Space) :
    SignedChart.iso w (phaseMap (p flat σ) w x) = x := by
  rw [flat_signed]
  exact (SeedChart.chart_formula flat_smooth_phase w x).symm.trans (congrFun (SeedChart.flat_chart w) x)

theorem flat_zero : globalSize (Bounds.deviation flat) = 0 := by
  rw [Bounds.deviation,sub_self]
  have h : ∀ (x : Space) (w : Sphere), SelectedAngular.ArcBounds 0 w x 0 := by
    intro x w
    have hz (d : ForcedStrip.Direction w) (i : ℕ) :
        SelectedAngular.jet 0 w d i = fun _ => 0 := by
      funext y
      simp [SelectedAngular.jet]
    refine ⟨by simp,fun d => ?_,fun d => ?_,?_,fun d => ?_⟩
    · rw [hz]; simp
    · rw [hz]; simp
    · change ‖fderiv ℝ (fun _ : Space => (0:ℝ)) x‖ ≤ 0
      rw [fderiv_const_apply,ContinuousLinearMap.opNorm_zero]
    · rw [hz,fderiv_const_apply,ContinuousLinearMap.opNorm_zero]
  have hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ (0 : Seed) := contMDiff_const
  have he := SelectedAngular.total le_rfl fun x w =>
    SelectedRound.pointwise (hs (x,w)) (h x w)
  rw [mul_zero,ENNReal.ofReal_zero] at he
  exact le_antisymm he zero_le

end Curvature.Initial.PhysicalSeed
