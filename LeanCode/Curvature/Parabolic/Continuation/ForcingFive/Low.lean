import Curvature.Parabolic.Continuation.ForcingFive.Norms
import Curvature.Parabolic.Continuation.ForcingFive.Exterior
import Curvature.Parabolic.Continuation.ForcingFive.Expansion.Leibniz

/-!
# Lower-weight terms of the graph forcing

In `st:strip:forcing-five`, a term of weight zero has a scalar
coefficient. On the bounded disk we use the constant majorant,
and on the complement use the norm of the slope. A single bound
works for every height and every radius below the supplied limit.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive

open Graph (Plane Field size deviation)
open Graph.Coefficient (cost cost_nonneg)
open Sobolev (directional classicalGradient Hs)
open Expansion (Term Letter Good)
open Threshold (Gstar Gstar_one)

theorem disk_estimate (D M : ℝ) : Estimate (disk D M) (diskCost D M) :=
  ⟨memLp_indicator_const _ measurableSet_closedBall _
    (Or.inr (isCompact_closedBall _ _).measure_lt_top.ne),le_rfl⟩

variable {R lo hi e M D : ℝ} {g k : Field} {t : Term} {n : ℕ}
    {r : Plane → ℝ} {u : H 9}
    (h : Data R lo hi g k) (hg : deviation g ≤ e) (he : 0 ≤ e) (he' : e ≤ 1/10)
    (hm : size 6 g k ≤ M)
    (hr : ContDiff ℝ ∞ r) (hu : ∀ x, Hs.realRepresentative u x = r x)
    (hp : ∀ x, ‖classicalGradient r x‖ ≤ e)

theorem term_le (s : ℝ) (x : Plane) (hp : ‖classicalGradient r x‖ ≤ 1)
    {B : ℝ} (hb : |directional (t.partials.map Letter.dir) (fields g k t.label)
      (pack s x (r x) (classicalGradient r x))| ≤ B) :
    |t.value (fields g k) s r x| ≤ B * lengths t.factors r x := by
  rw [Term.value,abs_mul]
  exact mul_le_mul hb (factors_le _ hp) (abs_nonneg _) ((abs_nonneg _).trans hb)

include h hg he' hm hr hu hp

theorem zero_term (hd : R ≤ D) (s : ℝ) (hn : n ≤ 5) (ht : Good n t) (hz : t.weight = 0) :
    Estimate (t.value (fields g k) s r) (diskCost D M + sixth u) := by
  refine ((disk_estimate D M).add (gradient_estimate hr hu)).dominate
    (Expansion.value_smooth hr (fields_smooth h) s t).continuous ?_
  intro x
  have hx := (hp x).trans (show e ≤ 1 by linarith)
  rw [Pi.add_apply,disk]
  by_cases hdisk : x ∈ closedBall (0 : Plane) D
  · rw [indicator_of_mem hdisk]
    have hb := general_bound h (hg.trans (by linarith)) hm t.label
      (ht.partials.trans hn) s x (r x) hx
    refine (term_le s x hx hb).trans ?_
    rw [lengths_zero hz,mul_one]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [indicator_of_notMem hdisk,zero_add]
    obtain ⟨hc,hl⟩ := ht.zero hz
    have hex := hd.trans_lt (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hdisk))
    have hb := scalar_bound h _ hl s hex (r x) (classicalGradient r x)
    rw [← hc] at hb
    refine (term_le s x hx hb).trans ?_
    rw [lengths_zero hz,mul_one]

include he in
theorem low_term (s : ℝ) (hn : n ≤ 5) (ht : Good n t) (hz : 0 < t.weight) (hw : t.weight ≤ 5) :
    Estimate (t.value (fields g k) s r) (cost 5 1 M * (Gstar^6 * sixth u)) := by
  have hc := cost_nonneg 5 zero_le_one ((Graph.size_nonneg _ _ _).trans hm)
  have he₁ : e ≤ 1 := by linarith
  have hl := low_lengths hr hu he he₁ hp (ht.factors.trans (by omega)) hz hw
  refine (hl.scale hc).dominate (Expansion.value_smooth hr (fields_smooth h) s t).continuous ?_
  intro x
  exact term_le s x ((hp x).trans he₁) (general_bound h (hg.trans (by linarith)) hm
    t.label (ht.partials.trans hn) s x (r x) ((hp x).trans he₁))

end Curvature.Parabolic.Continuation.ForcingFive
