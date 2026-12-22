import Curvature.Initial.SelectedAngular.Vertical
import Curvature.Initial.SelectedGradient
import Curvature.Initial.SelectedIntegral

/-!
# Uniform values of the first and second angular derivatives on the open strip
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedAngular
open Angular (Sphere planeAt)
open ForcedStrip (Phase Types Direction Datum)
open Parabolic.Graph (Field Ambient Label Plane)
open CutoffData (R U Spatial)
open Continuity (times box)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open ForcedStrip
variable {τ : Types} {CL ε Cp : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    {x : Ambient} (H : Datum τ CL ε g k F) (hs : ε ≤ Second.threshold CL)

def budget (CL L : ℝ) :=
  max CL (max L (2 * L * (4 + SelectedIntegral.constant CL)))

theorem budget_one (h : 1 ≤ CL) (L : ℝ) : 1 ≤ budget CL L :=
  h.trans (le_max_left ..)

include H

theorem height (hx : x ∈ F.inside w) : |R F (x,w)| ≤ CL * ε := by
  obtain ⟨z,hz,rfl⟩ := hx.1
  change |F.u (F.X w z,w) - ⟪F.X w z,w.val⟫| ≤ _
  rw [F.u_X w hz,F.height_X,abs_sub_comm]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (H.low.height w z hz)

include hs

theorem value {L : ℝ} (hL : 0 ≤ L) (d : Direction w)
    (ht : ∀ z ∈ box 2, |F.dt w z| ≤ 2) (i : ℕ)
    (hg : ∀ x ∈ F.inside w,
      ‖fderiv ℝ (jet (R F) w d i) x‖ ≤ L * (ε + |F.secondLapse w g d x|))
    (hx : x ∈ F.inside w) :
    |jet (R F) w d i x| ≤ budget CL L * ε := by
  let z := F.labels w x
  let v (s : ℝ) := |F.secondLapse w g d (F.X w (s,z.2))|
  have he := H.ambient.positive
  have ht' : z.1 ∈ Ioo (-2:ℝ) 2 := hx.2
  have hv : IntegrableOn v (times 2) volume := SelectedIntegral.integrable H d z.2
  have hc : IntegrableOn (fun _ : ℝ => ε) (times 2) volume := continuous_const.integrableOn_Icc
  have hl := vertical (P := jet (R F) w d i) z.2 ht
    (fun _ hy => SelectedGradient.differentiable H d hy i)
    (fun _ hy => incoming F d i hy) ((hc.add hv).const_mul L)
    (fun _ _ => mul_nonneg hL (add_nonneg he.le (abs_nonneg _)))
    (fun _ hy => hg _ (interior F w z.2 hy)) ht'
  change |jet (R F) w d i (F.X w (F.labels w x))| ≤ _ at hl
  rw [F.X_labels w hx.1,integral_const_mul,integral_add' hc hv,setIntegral_const] at hl
  have hv' : (∫ s in times 2, v s) ≤ SelectedIntegral.constant CL * ε :=
    SelectedIntegral.bound H hs d z.2
  have hμ : volume.real (times 2) = 4 := by
    norm_num [Continuity.times,Measure.real,Real.volume_Icc]
  rw [hμ,smul_eq_mul] at hl
  refine hl.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hv') hL) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  refine le_trans (b := 2 * L * (4 + SelectedIntegral.constant CL) * ε) (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) he.le

theorem arc {L : ℝ} (hL : 0 ≤ L)
    (ht : ∀ z ∈ box 2, |F.dt w z| ≤ 2)
    (hg : ∀ d : Direction w, ∀ x ∈ F.inside w,
      ‖Optical.Dx (R F) w x‖ ≤ L * ε ∧
      ‖fderiv ℝ (jet (R F) w d 1) x‖ ≤ L * ε ∧
      ‖fderiv ℝ (jet (R F) w d 2) x‖ ≤ L * (ε + |F.secondLapse w g d x|))
    (d₀ : Direction w) (hx : x ∈ F.inside w) :
    ArcBounds (R F) w x (budget CL L * ε) where
  value := (height H hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) H.ambient.positive.le)
  first d := value H hs hL d ht 1 (fun _ hy => (hg d _ hy).2.1.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hL)) hx
  second d := value H hs hL d ht 2 (fun _ hy => (hg d _ hy).2.2) hx
  spatial := (hg d₀ x hx).1.trans (mul_le_mul_of_nonneg_right
    ((le_max_left ..).trans (le_max_right ..)) H.ambient.positive.le)
  mixed d := (hg d x hx).2.1.trans (mul_le_mul_of_nonneg_right
    ((le_max_left ..).trans (le_max_right ..)) H.ambient.positive.le)

end Curvature.Initial.SelectedAngular
