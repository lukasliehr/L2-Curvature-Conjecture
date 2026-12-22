import Curvature.Initial.Rectangular.Basic

/-!
# One-dimensional differences in the rectangular multiplier

For Lemma 62.12 (`st:initial-dd:near-supply:series`) an inactive
edge evaluates the upper endpoint. Active edges can be traversed
in either direction. Their cost is the absolute length.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.Rectangular

open FIO (X)
set_option maxHeartbeats 480000

structure Edge where
  start : ℝ
  stop : ℝ
  active : Bool

namespace Edge

variable (E : Edge)

def interval := segment ℝ E.start E.stop

def weight := if E.active then |E.stop - E.start| else 1

def act (f : ℝ → ℂ) := if E.active then f E.stop - f E.start else f E.stop

theorem start_mem : E.start ∈ E.interval := left_mem_segment ..
theorem stop_mem : E.stop ∈ E.interval := right_mem_segment ..

theorem nonneg : 0 ≤ E.weight := by unfold weight; split <;> positivity

theorem measurable {ι : Type*} [MeasurableSpace ι] {f : ι → ℝ → ℂ}
    (h : ∀ t, Measurable (fun x => f x t)) : Measurable (fun x => E.act (f x)) := by
  by_cases ha : E.active
  · simp only [act,ha,if_true]
    exact (h _).sub (h _)
  · simp only [act,ha]
    exact h _

theorem limit {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℂ} {g : ℝ → ℂ}
    (h : ∀ t ∈ E.interval, Tendsto (fun x => f x t) l (𝓝 (g t))) :
    Tendsto (fun x => E.act (f x)) l (𝓝 (E.act g)) := by
  by_cases ha : E.active
  · simp only [act,ha,if_true]
    exact (h _ E.stop_mem).sub (h _ E.start_mem)
  · simp only [act,ha]
    exact h _ E.stop_mem

theorem derivative {f : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {c x : ℝ}
    (h : ∀ t ∈ E.interval, HasDerivAt (fun y => f y t) (c • g t) x) :
    HasDerivAt (fun y => E.act (f y)) (c • E.act g) x := by
  by_cases ha : E.active
  · simp only [act,ha,if_true,smul_sub]
    exact (h _ E.stop_mem).sub (h _ E.start_mem)
  · simp only [act,ha]
    exact h _ E.stop_mem

theorem bound {f g : ℝ → ℂ} {B c : ℝ} (hc : |c| ≤ 1) (hf : ‖f E.stop‖ ≤ B)
    (hd : ∀ t ∈ E.interval, HasDerivAt f (c • g t) t)
    (hb : ∀ t ∈ E.interval, ‖g t‖ ≤ B) :
    ‖E.act f‖ ≤ B * E.weight := by
  unfold act weight
  split
  · have hh (t) (ht : t ∈ E.interval) : ‖c • g t‖ ≤ B := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hb t ht)
    simpa only [Real.norm_eq_abs] using
      (convex_segment E.start E.stop).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f) (f' := fun t => c • g t)
        (fun t ht => (hd t ht).hasDerivWithinAt) hh E.start_mem E.stop_mem
  · rwa [mul_one]

end Edge

def mixed (i j k : Edge) (f : ℝ → ℝ → ℝ → ℂ) :=
  k.act fun z => j.act fun y => i.act fun r => f r y z

theorem mixed_measurable {ι : Type*} [MeasurableSpace ι] (i j k : Edge)
    {f : ι → ℝ → ℝ → ℝ → ℂ} (h : ∀ r y z, Measurable (fun x => f x r y z)) :
    Measurable (fun x => mixed i j k (f x)) := by
  unfold mixed
  apply Edge.measurable
  intro z
  apply Edge.measurable
  intro y
  exact i.measurable fun r => h r y z

theorem mixed_limit {ι : Type*} {l : Filter ι} (i j k : Edge)
    {f : ι → ℝ → ℝ → ℝ → ℂ} {g : ℝ → ℝ → ℝ → ℂ}
    (h : ∀ r ∈ i.interval, ∀ y ∈ j.interval, ∀ z ∈ k.interval,
      Tendsto (fun x => f x r y z) l (𝓝 (g r y z))) :
    Tendsto (fun x => mixed i j k (f x)) l (𝓝 (mixed i j k g)) := by
  unfold mixed
  apply Edge.limit
  intro z hz
  apply Edge.limit
  intro y hy
  exact i.limit fun r hr => h r hr y hy z hz

end Curvature.Initial.Rectangular
