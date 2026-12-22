import Curvature.Exterior.Pullback
import Curvature.Exterior.GraphLapse

/-!
# Return to the normal spatial labels

Lemma 70.19 (`st:fd094-1:pullback`). At order m the scalar estimate
uses model constants through m+4. The two forms use the next order of
the trajectory map, so their common estimate uses the model constants
through m+5. These bounds hold on every time slice, including both caps.
-/

open Filter Metric Set
open scoped ENNReal Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Pullback

open Einstein (SpatialVector)
open Interior (O)
open Initial.Annulus (cNorm)

variable {K τ L L₁ : ℝ}

theorem scalar_estimate (m : ℕ) (hK : 1 ≤ K) (hτ : 0 < τ) (hL : 1 ≤ L) (H : ℝ) (h₁ : 0 ≤ L₁) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {p : Parameters} {η M t : ℝ} {f : Fields} {j : ℕ}
      {c : SpatialVector} {C : ℕ → ℝ} {Y : Trajectory.Field}
      (d : Comparison p η f j c τ M C), Buffered d H Y → p.K ≤ K →
      (∀ r ∈ Icc 0 (width f j), ∀ z ∈ O (1/4),
        |d.graphLapse Y r z - 1| ≤ L₁*(η^2/radius j)) →
      t ∈ Icc 0 (width f j) → (∀ i ≤ m+4, C i ≤ L) →
      cNorm Trajectory.inner m ((f.scaled (radius j) c).lapse t - 1) ≤
        ENNReal.ofReal (B * (η^2 / radius j)) := by
  obtain ⟨A,hA,ha⟩ := GraphLapse.estimate m hK hτ hL H h₁
  obtain ⟨B,hB,hb⟩ := scalar_controlled m H hL hτ (zero_le_one.trans hA)
  refine ⟨B,hB,?_⟩
  intro p η M t f j c C Y d h hp hn ht hc
  exact hb d h (fun _ hr => ha d h hp hn hr hc) ht (fun i hi => hc i (by omega))

theorem estimate (m : ℕ) (hK : 1 ≤ K) (hτ : 0 < τ) (hL : 1 ≤ L) (H : ℝ) (h₁ : 0 ≤ L₁) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {p : Parameters} {η M t : ℝ} {f : Fields} {j : ℕ}
      {c : SpatialVector} {C : ℕ → ℝ} {Y : Trajectory.Field}
      (d : Comparison p η f j c τ M C), Buffered d H Y → p.K ≤ K →
      (∀ r ∈ Icc 0 (width f j), ∀ z ∈ O (1/4),
        |d.graphLapse Y r z - 1| ≤ L₁*(η^2/radius j)) →
      t ∈ Icc 0 (width f j) → (∀ i ≤ m+5, C i ≤ L) →
      cNorm Trajectory.inner m ((f.scaled (radius j) c).spatial t - 1) +
        cNorm Trajectory.inner m ((f.scaled (radius j) c).k t) ≤
          ENNReal.ofReal (B * f.enlarged η j) ∧
      cNorm Trajectory.inner m ((f.scaled (radius j) c).lapse t - 1) ≤
          ENNReal.ofReal (B * (η^2 / radius j)) := by
  obtain ⟨A,hA,ha⟩ := GraphLapse.estimate (m+1) hK hτ hL H h₁
  obtain ⟨B,hB,hb⟩ := forms_controlled m H hL hτ (zero_le_one.trans hA)
  obtain ⟨D,_,hd⟩ := scalar_estimate m hK hτ hL H h₁
  refine ⟨max B D,hB.trans (le_max_left ..),?_⟩
  intro p η M t f j c C Y d h hp hn ht hc
  constructor
  · exact (hb d h (fun _ hr => ha d h hp hn hr hc) ht (fun i hi => hc i (by omega))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) (d.scales h).2.1))
  exact (hd d h hp hn ht (fun i hi => hc i (by omega))).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) (d.scales h).1.1))

end Curvature.Exterior.Pullback
