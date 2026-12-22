import Curvature.Exterior.Pullback.Cartesian
import Curvature.Exterior.GraphFields

/-!
# Graph bounds in normal coordinates

For Lemma 70.19 (`st:fd094-1:pullback`), use the metric, second form
and spatial normal from the graph estimate. Retain the graph lapse
bounds as a separate input at precisely the order needed. All estimates
are simultaneous in time on the same closed interval.
-/

open Filter Metric Set
open scoped ENNReal Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Pullback

open Einstein (SpatialVector)
open Interior (O)
open Optical.JetProducts (jet)
open Initial.Annulus (cNorm)

variable {p : Parameters} {η τ M H t G L A : ℝ} {f : Fields} {j m : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : Trajectory.Field}

def LapseJets (d : Comparison p η f j c τ M C) (Y : Trajectory.Field) (m : ℕ) (A : ℝ) :=
  ∀ r ∈ Icc 0 (width f j), ∀ z ∈ O (1/8),
    jet m (fun u => d.graphLapse Y r u - 1) z ≤ A * (η^2 / radius j)

theorem motion_of_jets (hg : ∀ t ∈ Icc 0 (width f j), GraphFields.Jets m d Y t G)
    (hn : LapseJets d Y m A) : Motion d Y m G A :=
  fun r hr z hz => ⟨(hg _ hr).spatial z (ball_subset_ball (by norm_num) hz),hn r hr z hz⟩

theorem forms_of_jets (hg : ∀ t ∈ Icc 0 (width f j), GraphFields.Jets (m+1) d Y t G) :
    Forms d Y m G := by
  intro r hr z hz
  have hm : z ∈ O (1/4) := ball_subset_ball (by norm_num) hz
  exact ⟨(Optical.JetProducts.mono (Nat.le_succ m)).trans ((hg _ hr).metric _ hm),
    (Optical.JetProducts.mono (Nat.le_succ m)).trans ((hg _ hr).second _ hm)⟩

theorem scalar_controlled (m : ℕ) (H : ℝ) (hL : 1 ≤ L) (hτ : 0 < τ) (hA : 0 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {p : Parameters} {η M t : ℝ} {f : Fields} {j : ℕ}
      {c : SpatialVector} {C : ℕ → ℝ} {Y : Trajectory.Field}
      (d : Comparison p η f j c τ M C), Buffered d H Y → LapseJets d Y m A →
      t ∈ Icc 0 (width f j) → (∀ i ≤ m+2, C i ≤ L) →
      cNorm Trajectory.inner m ((f.scaled (radius j) c).lapse t - 1) ≤
        ENNReal.ofReal (B * (η^2 / radius j)) := by
  obtain ⟨G,hG,hg⟩ := GraphFields.jets m H hL hτ
  refine ⟨count m (lapseCost m G A),count_one ..,?_⟩
  intro p η M t f j c C Y d h hn ht hc
  exact scalar h (zero_le_one.trans hG) hA
    (motion_of_jets (fun _ hr => hg d h hr hc) hn) ht

theorem forms_controlled (m : ℕ) (H : ℝ) (hL : 1 ≤ L) (hτ : 0 < τ) (hA : 0 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {p : Parameters} {η M t : ℝ} {f : Fields} {j : ℕ}
      {c : SpatialVector} {C : ℕ → ℝ} {Y : Trajectory.Field}
      (d : Comparison p η f j c τ M C), Buffered d H Y → LapseJets d Y (m+1) A →
      t ∈ Icc 0 (width f j) → (∀ i ≤ m+3, C i ≤ L) →
      cNorm Trajectory.inner m ((f.scaled (radius j) c).spatial t - 1) +
        cNorm Trajectory.inner m ((f.scaled (radius j) c).k t) ≤
          ENNReal.ofReal (B * f.enlarged η j) := by
  obtain ⟨G,hG,hg⟩ := GraphFields.jets (m+1) H hL hτ
  refine ⟨formsCost m G A G,formsCost_one ..,?_⟩
  intro p η M t f j c C Y d h hn ht hc
  have hh (r) (hr : r ∈ Icc 0 (width f j)) := hg d h hr hc
  exact forms h (zero_le_one.trans hG) hA (motion_of_jets hh hn) (forms_of_jets hh) ht

end Curvature.Exterior.Pullback
