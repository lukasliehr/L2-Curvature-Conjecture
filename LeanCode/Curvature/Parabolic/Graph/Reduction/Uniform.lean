import Curvature.Parabolic.Graph.Reduction.Coefficients
import Curvature.Parabolic.Graph.Reduction.Trace

/-!
# Analytic coefficient data at each translated parameter

The seminorm and matrix bounds use the original radius. All
parameters use one and the same contraction time.
-/

open Filter Metric Set
open scoped ENNReal Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Reduction

open Coefficient (coeff J Source)
open Sobolev (Domain)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000

namespace Family
variable {d : ℕ} (F : Family d)

theorem A_shift (p : Domain d × Plane) (t : ℝ) (y : Plane) (z : Ambient) :
    F.A p (t,y,z) = F.A (p.1,0) (t,y+p.2,z) := by
  simp only [A,a,Function.comp_apply,shift,add_zero]

theorem B_shift (p : Domain d × Plane) (t : ℝ) (y : Plane) (z : Ambient) :
    F.B p (t,y,z) = F.B (p.1,0) (t,y+p.2,z) := by
  simp only [B,b,Function.comp_apply,shift,add_zero]

theorem metric_smooth : ContDiffOn ℝ ∞ (Function.uncurry F.g) (F.Λ ×ˢ univ) :=
  F.joint_smooth.fst.congr (fun _ _ => rfl)

theorem tensor_smooth : ContDiffOn ℝ ∞ (Function.uncurry F.k) (F.Λ ×ˢ univ) :=
  F.joint_smooth.snd.congr (fun _ _ => rfl)

def input (w : (Domain d × Plane) × Source) : Domain d × Source :=
  (w.1.1,shift F.c w.1.2 w.2)

theorem input_smooth : ContDiff ℝ ∞ F.input := by
  unfold input shift
  exact contDiff_fst.fst.prodMk ((contDiff_const.add contDiff_snd.fst).prodMk
    ((contDiff_snd.snd.fst.add contDiff_fst.snd).prodMk contDiff_snd.snd.snd))

def output (z : Domain d × Source) := coeff (J (F.g z.1) (F.k z.1) z.2)

theorem output_smooth : ContDiffOn ℝ ∞ F.output (F.Λ ×ˢ univ) :=
  Coefficient.coefficients_family F.isOpen F.data F.metric_smooth F.tensor_smooth

theorem shifted_smooth : ContDiffOn ℝ ∞ (F.output ∘ F.input) (F.P ×ˢ univ) :=
  F.output_smooth.comp F.input_smooth.contDiffOn fun _ hw => ⟨hw.1.1,trivial⟩

theorem A_smooth : ContDiffOn ℝ ∞ (Function.uncurry F.A) (F.P ×ˢ univ) :=
  (flatten.contDiff.comp_contDiffOn F.shifted_smooth).congr (fun _ _ => rfl)

theorem B_smooth : ContDiffOn ℝ ∞ (Function.uncurry F.B) (F.P ×ˢ univ) :=
  (scalar.contDiff.comp_contDiffOn F.shifted_smooth).congr (fun _ _ => rfl)

theorem mat_le {p : Domain d × Plane} (hp : p ∈ F.P)
    (t : ℝ) (y : Plane) (z : Ambient) (hz : ‖Coefficients.slope z‖ ≤ 2*η) :
    ‖F.A p (t,y,z)‖ ≤ 3*Coefficients.δ₀/4 := by
  have hd := F.data _ hp.1
  rw [A,a_norm hd]
  exact hd.leading_small Coefficients.δ₀_pos (F.small _ hp.1) hz _ _ _ _

theorem data_at {p : Domain d × Plane} (hp : p ∈ F.P) :
    Coefficients.Data (F.A p) (F.B p) (-p.2) F.r :=
  Reduction.data (F.data _ hp.1) _ _

theorem bounds {p : Domain d × Plane} (hp : p ∈ F.P) :
    Coefficients.Bounds (F.A p) (F.B p) (-p.2) F.r (F.trace p) F.K η (C F.K F.M) := by
  have hk := F.K_nonneg
  have hs := CS_pos
  have hρ : 0 ≤ Coefficients.ρ F.K := by unfold Coefficients.ρ Coefficients.R; positivity
  have hg := (F.small _ hp.1).trans ((epsilon_le _).trans (by norm_num : (1:ℝ)/8 ≤ 1/4))
  refine ⟨F.data_at hp,F.trace_norm hp,η_pos,Coefficient.cost_nonneg _ hρ F.M_nonneg,
    gamma_le (F.data _ hp.1) hg (F.size_le _ hp.1) hρ _ _,F.trace_slope hp,?_⟩
  intro t y z hz
  exact (F.mat_le hp t y z hz).trans (by linarith [Coefficients.δ₀_pos])

end Family
end Curvature.Parabolic.Graph.Reduction
