import Curvature.Analysis.CalderonZygmund.Setting.Multiplier
import Curvature.Analysis.DominatedNorm
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Common bounded truncations in every finite norm

Lemma 11.19 (`st:cz-a:interpolation`) and Theorem 11.20
(`sc:cz:Lp`). Representatives can be selected before truncating.
The same sequence converges in both norms of every intersection.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Elliptic.CZ

def truncationSet (f : X → ℂ) (n : ℕ) := ball (0 : X) n ∩ {x | ‖f x‖ ≤ n}
def truncate (f : X → ℂ) (n : ℕ) := (truncationSet f n).indicator f

variable {f : X → ℂ}

theorem measurable_truncationSet (hf : Measurable f) (n : ℕ) :
    MeasurableSet (truncationSet f n) :=
  measurableSet_ball.inter (measurableSet_le hf.norm measurable_const)

theorem truncate_measurable (hf : Measurable f) (n : ℕ) : Measurable (truncate f n) :=
  hf.indicator (measurable_truncationSet hf n)

theorem truncate_compact (f : X → ℂ) (n : ℕ) : HasCompactSupport (truncate f n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) n)
    (support_indicator_subset.trans (inter_subset_left.trans ball_subset_closedBall))

theorem truncate_bound (f : X → ℂ) (n : ℕ) (x : X) : ‖truncate f n x‖ ≤ n := by
  by_cases hx : x ∈ truncationSet f n
  · rw [truncate,indicator_of_mem hx]
    exact hx.2
  · simp [truncate,hx]

theorem truncate_memLp (hf : Measurable f) (n : ℕ) (q : ℝ≥0∞) :
    MemLp (truncate f n) q volume :=
  (truncate_compact f n).memLp_of_bound (truncate_measurable hf n).aestronglyMeasurable n
    (.of_forall (truncate_bound f n))

theorem eventually_truncationSet (f : X → ℂ) (x : X) :
    ∀ᶠ n in atTop, x ∈ truncationSet f n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖f x‖)] with n h hn
  exact ⟨by simpa [mem_ball] using h,hn⟩

theorem truncate_limit (f : X → ℂ) (x : X) :
    Tendsto (fun n => truncate f n x) atTop (𝓝 (f x)) :=
  EventuallyEq.tendsto ((eventually_truncationSet f x).mono fun _ h => indicator_of_mem h _)

theorem truncate_congr {g : X → ℂ} (h : f =ᵐ[volume] g) (n : ℕ) :
    truncate f n =ᵐ[volume] truncate g n := by
  filter_upwards [h] with x hx
  have he : x ∈ truncationSet f n ↔ x ∈ truncationSet g n := by simp [truncationSet,hx]
  by_cases hm : x ∈ truncationSet f n
  · rw [truncate,truncate,indicator_of_mem hm,indicator_of_mem (he.mp hm),hx]
  · rw [truncate,truncate,indicator_of_notMem hm,indicator_of_notMem (mt he.mpr hm)]

theorem truncate_tendsto {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hf : MemLp f p volume) :
    Tendsto (fun n => eLpNorm (truncate f n - f) p volume) atTop (𝓝 0) := by
  obtain ⟨g,hg,he⟩ := hf.1
  have hm := hf.ae_eq he
  have h := (DominatedNorm.tails hp (lt_top_iff_ne_top.mpr hp') hm
    (A := fun n => (truncationSet g n)ᶜ)
    (fun n => (measurable_truncationSet hg.measurable n).compl)
    (.of_forall fun x => (eventually_truncationSet g x).mono fun _ hx => not_not.mpr hx)).2.1
  refine h.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [eLpNorm_congr_ae ((truncate_congr he n).sub he),← eLpNorm_neg]
  refine eLpNorm_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ truncationSet g n <;> simp [truncate,hx]

end Curvature.Elliptic.CZ
