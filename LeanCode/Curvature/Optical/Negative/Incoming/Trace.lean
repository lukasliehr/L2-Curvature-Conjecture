import Curvature.Optical.Negative.Incoming.Full
import Curvature.Optical.Negative.Incoming.Symmetric

/-!
# Trace of the incoming commutator

Lemma 75.43 (`st:fd109-2:incoming-parts`). The skew part of the
curvature contributes nothing to the trace. The trace of the ordered
product is the full contraction since the outgoing form is symmetric.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M} (b : Basis ι ℝ (ℝ × E))

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def mu := act f.B f.tau - f.nu * f.tau

def divZeta := f.screen.trace (f.torsionGradient b)

def chiBarHat := f.screen.traceFree f.chiBar

theorem smooth_mu : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ f.mu O :=
  (smooth_action a.smooth f.isOpen f.phase.smooth_Lbar f.phase.smooth_tau).sub
    (f.smooth_nu.mul f.phase.smooth_tau)

theorem screenBasis (hp : p ∈ O) :
    ∃ e : Basis (Fin 2) ℝ (f.screen.fibre p).plane,
      Observer.OrthoFrame (f.screen.fibre p).gamma e := by
  letI := tangent_finite A p
  let h := f.screen.validAt hp
  exact exists_ortho_frame (B := (f.screen.fibre p).gamma)
    (fun u v => h.symm _ _) h.positive (f.screen_rank hp)

theorem incomingCurvature_symm (hp : p ∈ O) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.incomingCurvature p) x y + bilinear (f.incomingCurvature p) y x =
      2 * f.rho p * (f.screen.fibre p).gamma x y := by
  letI := tangent_finite A p
  have hd : finrank ℝ (TangentSpace A p) = 4 := (tangent_finrank (I := A) p).trans f.dimension_four
  let o := (finBasisOfFinrankEq ℝ (TangentSpace A p) hd).orientation
  have hs : (f.screen.fibre p).gamma y x = (f.screen.fibre p).gamma x y :=
    (f.screen.validAt hp).symm _ _
  rw [f.incomingCurvature_oriented hp o x y, f.incomingCurvature_oriented hp o y x, hs,
    Contraction.area_skew _ _ y x]
  ring

theorem incomingCurvature_trace (hp : p ∈ O) :
    f.screen.trace f.incomingCurvature p = 2 * f.rho p := by
  letI := tangent_finite A p
  obtain ⟨e,he⟩ := f.screenBasis hp
  have H (i) : bilinear (f.incomingCurvature p) (e i) (e i) = f.rho p := by
    have h := f.incomingCurvature_symm hp (e i) (e i)
    rw [he i i, if_pos rfl] at h
    linarith only [h]
  rw [f.screen.trace_sum hp he, Fin.sum_univ_two, H, H, two_mul]

theorem incomingProduct_trace (hp : p ∈ O) :
    f.screen.trace f.incomingProduct p = f.screen.pair f.chi f.chiBar p := by
  letI := tangent_finite A p
  obtain ⟨e,he⟩ := f.screenBasis hp
  rw [f.screen.trace_sum hp he, f.screen.pair_sum hp he, incomingProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [f.screen.orderedProduct_sum hp _ _ he]
  exact Finset.sum_congr rfl fun j _ => by rw [f.phase.chi_symm hp (e j) (e i), mul_comm]

theorem torsion_trace (hp : p ∈ O) :
    f.screen.trace (f.torsionGradient b + f.torsionSquare) p =
      f.divZeta b p + f.screen.normSq f.zeta p := by
  letI := tangent_finite A p
  obtain ⟨e,he⟩ := f.screenBasis hp
  rw [divZeta, ScreenField.normSq, ← f.screen.trace_outer hp, ← torsionSquare,
    f.screen.trace_sum hp he, f.screen.trace_sum hp he, f.screen.trace_sum hp he,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, bilinear_apply, value, map_add]

theorem B_tau (hp : p ∈ O) :
    act f.B f.tau p = f.nu p * f.tau p +
      2 * (f.divZeta b p + f.screen.normSq f.zeta p) -
      f.screen.pair f.chi f.chiBar p + 2 * f.rho p := by
  letI := tangent_finite A p
  obtain ⟨e,he⟩ := f.screenBasis hp
  change act f.B (f.screen.trace f.chi) p = _
  rw [f.screen.act_trace (f.phase.isForm_chi b) hp, ← f.incomingCurvature_trace hp,
    ← f.incomingProduct_trace hp, ← f.torsion_trace b hp, (f.traces hp he).1,
    f.screen.trace_sum hp he, f.screen.trace_sum hp he, f.screen.trace_sum hp he,
    f.screen.trace_sum hp he, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [f.incoming_apply b hp]
  simp only [Pi.add_apply, bilinear_apply, value, map_add]

theorem div_zeta (hp : p ∈ O) :
    f.divZeta b p = f.mu p / 2 - f.rho p +
      f.screen.pair f.chi f.chiBar p / 2 - f.screenNorm f.zeta p ^ 2 := by
  rw [mu, Pi.sub_apply, Pi.mul_apply, f.B_tau b hp, f.screenNorm_sq hp]
  ring

end Curvature.Optical.Negative
