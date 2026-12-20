import Curvature.Harmonic.Gluing.Smooth
import Curvature.Harmonic.Gluing.Representation
import Curvature.Harmonic.Approximation.Sum

/-!
# Glued Euclidean coordinates on the approximation

Lemma 17.57 (`st:fd019-3:gluing`). Compose the fixed vector tests with
the local inverse charts. Scalar test convergence applies componentwise
and survives the finite sum. At the base chart this controls the
normalizing translation, also in the order zero L² norm.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Finset
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.EuclideanData

open Approximation
local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, T2Space (M j)] {g : ∀ j, BilinearField I (M j)}
    {hg : ∀ j, IsRiemannian I (g j)} {p : ∀ j, M j} {ε s : ℝ} {A : Type v} [Fintype A]
    (D : EuclideanData hg p ε 1 s A)

private theorem test_composition (a b : A) (n : ℕ) :
    ContDiffOn ℝ ∞ (extend (D.χ b n) s (D.chartTest b) ∘ (D.χ a n).symm) (D.patch a) := by
  have hs : D.patch a ⊆ (D.χ a n).target := by rw [D.target]; exact D.patch_subset a
  have h := extend_contMDiff (D.atlas b n) (D.small_target b n)
    (D.chartTest_smooth b) (D.chartTest_compact b) (D.chartTest_support b)
  exact (h.comp_contMDiffOn
    ((contMDiffOn_symm_of_mem_maximalAtlas (D.atlas a n)).mono hs)).contDiffOn

omit [∀ j, T2Space (M j)] in
private theorem limit_smooth (a : A) : ContDiffOn ℝ ∞ (D.h a) (D.patch a) :=
  (D.regular a).mono (by rw [D.source]; exact D.patch_subset a)

omit [∀ j, T2Space (M j)] in
private theorem test_limit_composition (a b : A) :
    ContDiffOn ℝ ∞ (extend (D.h b).symm s (D.chartTest b) ∘ D.h a) (D.patch a) :=
  (extend_contDiff (D.regular b) (D.inverse b) (D.small_source b) (D.chartTest_smooth b)
    (D.chartTest_compact b) (D.chartTest_support b)).comp_contDiffOn (D.limit_smooth a)

private theorem test_mixed (a b : A) :
    Mixed (D.patch a) (fun n => extend (D.χ b n) s (D.chartTest b) ∘ (D.χ a n).symm)
      (extend (D.h b).symm s (D.chartTest b) ∘ D.h a) := by
  refine Mixed.of_coordinates (D.patch_open a) (.of_forall (D.test_composition a b))
    (D.test_limit_composition a b) ?_
  intro i
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
  have hs := tsupport_comp_subset (map_zero L) (D.chartTest b)
  have hc : HasCompactSupport (L ∘ D.chartTest b) :=
    IsCompact.of_isClosed_subset (D.chartTest_compact b) (isClosed_tsupport _) hs
  have h := D.tests a b (D.patch a) (D.patch_open a) (D.patch_closure a) (L ∘ D.chartTest b)
    (L.contDiff.comp (D.chartTest_smooth b)) hc (hs.trans (D.chartTest_support b))
  simp only [extend_comp _ _ _ (map_zero L)] at h
  exact h

theorem raw_mixed (a : A) :
    Mixed (D.patch a) (fun n => D.raw n ∘ (D.χ a n).symm) (D.h a) := by
  have h := Mixed.sum (D.patch_open a) (fun b => .of_forall (D.test_composition a b))
    (D.test_limit_composition a) (D.test_mixed a)
  refine h.congr (D.patch_open a) (.of_forall fun _ _ _ => rfl) (fun x hx => ?_)
  exact D.sum_limit (closedBall_subset_closedBall (by norm_num : (9:ℝ) ≤ 10)
    (ball_subset_closedBall hx.2))

theorem raw_center :
    Tendsto (fun n => D.raw n (p (D.start+n))) atTop (𝓝 0) := by
  have h := (D.raw_mixed D.base).uniform_slot (D.patch_open D.base)
    (.of_forall fun n => (D.raw_local_smooth D.base n).mono (D.patch_subset D.base))
    (D.limit_smooth D.base) (Nat.zero_le 2) default
  simp only [Mixed.slot_zero] at h
  simpa only [Function.comp_apply,D.center,D.origin] using h.tendsto_at D.patch_zero

theorem localMap_mixed (a : A) : Mixed (D.patch a) (D.localMap a) (D.h a) := by
  have hO : volume (D.patch a) < ⊤ :=
    (measure_mono (D.patch_subset a)).trans_lt measure_ball_lt_top
  exact (D.raw_mixed a).sub_const (D.patch_open a) hO
    (.of_forall fun n => (D.raw_local_smooth a n).mono (D.patch_subset a))
    (D.limit_smooth a) D.raw_center

/-- Smooth global maps on each manifold, the two local convergences,
and control of every representation on one common tail. -/
theorem gluing :
    (∀ n, ContMDiff I I ∞ (D.glued n) ∧ D.glued n (p (D.start+n)) = 0) ∧
    (∀ a, Mixed (D.patch a) (D.localMap a) (D.h a)) ∧
    ∀ᶠ n in atTop, ∀ q ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8,
      (∃ a w, w ∈ ball 0 s ∧ (D.χ a n).symm w = q) ∧
      ∀ a w, w ∈ ball 0 s → (D.χ a n).symm w = q →
        ‖D.h a w‖ ≤ 33/4 ∧ w ∈ D.patch a :=
  ⟨fun n => ⟨D.glued_smooth n,D.glued_center n⟩,D.localMap_mixed,
    D.representation_bound.mono fun n hn q hq => ⟨D.represent n hq,hn q hq⟩⟩

end Curvature.Harmonic.EuclideanData
