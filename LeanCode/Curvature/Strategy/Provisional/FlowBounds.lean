import Curvature.Strategy.Provisional.Labels
import Mathlib.Analysis.ODE.Gronwall

/-!
# Displacement and differential bounds for the normalized flow

For Lemma `st:fd152-3:flow`. A field with `‖D_xY‖ ≤ B` is `B`-Lipschitz on every slice. By
Grönwall's inequality the distance of two trajectories grows at most by the factor `e^{Bt}`, forward
and backward in time. This bounds the spatial differentials of the flow and of its inverse, and the
flow need not be differentiated in space. The displacement is at most the speed times the elapsed
time in either direction.
-/

open Filter Set
open scoped ContDiff NNReal Topology
noncomputable section

namespace Curvature.Optical.PrefixFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ K : ℝ} {B : ℝ≥0}
    {Y F G : ℝ × E → E} (h : PrefixFlow (Icc 0 τ) Y F G) {t : ℝ} (ht : t ∈ Icc 0 τ)
include h ht

theorem displacement (hK : ∀ s ∈ Icc 0 τ, ∀ x, ‖Y (s,x)‖ ≤ K) (x : E) :
    ‖F (t,x) - x‖ ≤ K * t := by
  have k := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le (h.solution x)
    (fun s hs => hK s hs _) ⟨le_rfl,ht.1.trans ht.2⟩ ht
  rwa [h.initial,sub_zero,Real.norm_of_nonneg ht.1] at k

theorem displacement_back (hK : ∀ s ∈ Icc 0 τ, ∀ x, ‖Y (s,x)‖ ≤ K) (x : E) :
    ‖G (t,x) - x‖ ≤ K * t := by
  have k := h.displacement ht hK (G (t,x))
  rwa [h.right t ht,norm_sub_rev] at k

omit h ht in
private theorem nhds_right {s r : ℝ} (hs : s ∈ Ico 0 r) : Icc 0 r ∈ 𝓝[Ici s] s :=
  mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)

variable (hY : ∀ s ∈ Icc 0 τ, LipschitzWith B fun x => Y (s,x))
include hY

theorem dist_flow (x y : E) : dist (F (t,x)) (F (t,y)) ≤ dist x y * Real.exp (B*t) := by
  have hs : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc_right ht.2
  have hc (z : E) : ContinuousOn (fun s => F (s,z)) (Icc 0 t) := fun s hr =>
    (h.solution z s (hs hr)).continuousWithinAt.mono hs
  have hd (z : E) (s : ℝ) (hr : s ∈ Ico 0 t) :
      HasDerivWithinAt (fun s => F (s,z)) (Y (s,F (s,z))) (Ici s) s :=
    (h.solution z s (hs ⟨hr.1,hr.2.le⟩)).mono_of_mem_nhdsWithin
      (nhds_right ⟨hr.1,hr.2.trans_le ht.2⟩)
  have k := dist_le_of_trajectories_ODE_of_mem (v := fun s z => Y (s,z)) (s := fun _ => univ)
    (δ := dist x y) (fun s hr => (hY s (hs ⟨hr.1,hr.2.le⟩)).lipschitzOnWith) (hc x) (hd x)
    (fun _ _ => mem_univ _) (hc y) (hd y) (fun _ _ => mem_univ _)
    (by rw [h.initial,h.initial]) t ⟨ht.1,le_rfl⟩
  rwa [sub_zero] at k

theorem dist_back (x y : E) : dist (G (t,x)) (G (t,y)) ≤ dist x y * Real.exp (B*t) := by
  have hs {r : ℝ} (hr : r ∈ Icc 0 t) : t - r ∈ Icc 0 τ :=
    ⟨sub_nonneg.mpr hr.2,(sub_le_self t hr.1).trans ht.2⟩
  have hd (z : E) (r : ℝ) (hr : r ∈ Icc 0 t) :
      HasDerivWithinAt (fun r => F (t-r,z)) (-Y (t-r,F (t-r,z))) (Icc 0 t) r := by
    have k := (h.solution z (t-r) (hs hr)).scomp r
      ((hasDerivAt_id r).const_sub t).hasDerivWithinAt fun _ hr => hs hr
    rwa [neg_one_smul] at k
  have hc (z : E) : ContinuousOn (fun r => F (t-r,z)) (Icc 0 t) := fun r hr =>
    (hd z r hr).continuousWithinAt
  have k := dist_le_of_trajectories_ODE_of_mem (v := fun r z => -Y (t-r,z)) (s := fun _ => univ)
    (f := fun r => F (t-r,G (t,x))) (g := fun r => F (t-r,G (t,y))) (δ := dist x y)
    (fun r hr => (hY _ (hs ⟨hr.1,hr.2.le⟩)).neg.lipschitzOnWith) (hc _)
    (fun r hr => (hd _ r ⟨hr.1,hr.2.le⟩).mono_of_mem_nhdsWithin (nhds_right hr))
    (fun _ _ => mem_univ _) (hc _)
    (fun r hr => (hd _ r ⟨hr.1,hr.2.le⟩).mono_of_mem_nhdsWithin (nhds_right hr))
    (fun _ _ => mem_univ _) (by rw [sub_zero,h.right t ht,h.right t ht]) t ⟨ht.1,le_rfl⟩
  rwa [sub_self,h.initial,h.initial,sub_zero] at k

/-- The differentials of the flow and of its inverse are at most `e^{Bt}`. -/
theorem fderiv_le (x : E) : ‖fderiv ℝ (fun y => F (t,y)) x‖ ≤ Real.exp (B*t) ∧
    ‖fderiv ℝ (fun y => G (t,y)) x‖ ≤ Real.exp (B*t) :=
  ⟨norm_fderiv_le_of_lipschitz ℝ (C := ⟨Real.exp (B*t),(Real.exp_pos _).le⟩)
      (.of_dist_le_mul fun x y => (h.dist_flow ht hY x y).trans_eq (mul_comm _ _)),
    norm_fderiv_le_of_lipschitz ℝ (C := ⟨Real.exp (B*t),(Real.exp_pos _).le⟩)
      (.of_dist_le_mul fun x y => (h.dist_back ht hY x y).trans_eq (mul_comm _ _))⟩

end Curvature.Optical.PrefixFlow

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical.NormalData (Event Sign Ψ)
open Optical.NormalizedPhase (AngularBasis join label label_fst)

variable {S Λ B C : ℝ} {T : TransportedDatum S} (h : UniformDatum T Λ)

namespace UniformDatum

/-- The displacement of the flow is at most `√Λ t` in either direction. -/
theorem flow_displacement (σ : Sign) (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    ‖h.flow σ θ (t,x) - x‖ ≤ √Λ * t ∧ ‖h.back σ θ (t,x) - x‖ ≤ √Λ * t :=
  ⟨(h.isFlow σ θ).displacement ht (fun _ hs => h.velocity_le σ θ hs) x,
    (h.isFlow σ θ).displacement_back ht (fun _ hs => h.velocity_le σ θ hs) x⟩

/-- A bound `B` of `D_x(nV)` on all slices bounds `D_xF_t` and its inverse by `e^B`. -/
theorem flow_differential {σ : Sign} {θ : Sphere} (hB : ∀ t ∈ Icc 0 S, ∀ x,
      ‖fderiv ℝ (fun y => rayVelocity T σ θ (t,y)) x‖ ≤ B) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    ‖fderiv ℝ (fun y => h.flow σ θ (t,y)) x‖ ≤ Real.exp B ∧
      ‖fderiv ℝ (fun y => h.back σ θ (t,y)) x‖ ≤ Real.exp B := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB t ht x)
  have hY (s : ℝ) (hs : s ∈ Icc 0 S) :
      LipschitzWith ⟨B,hB₀⟩ fun x => rayVelocity T σ θ (s,x) :=
    lipschitzWith_of_nnnorm_fderiv_le
      (((h.velocity_smooth σ θ).spatial hs).differentiable (by simp)) fun x => hB s hs x
  have he : Real.exp (B*t) ≤ Real.exp B :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hB₀ (ht.2.trans T.le_one))
  obtain ⟨k₁,k₂⟩ := (h.isFlow σ θ).fderiv_le ht hY x
  exact ⟨k₁.trans he,k₂.trans he⟩

end UniformDatum

end Curvature.Strategy.Provisional
