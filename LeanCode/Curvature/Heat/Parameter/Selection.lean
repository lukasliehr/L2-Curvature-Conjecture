import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Measurable minimizers from continuous test energies

For a fixed input test, a single countable collection suffices to attain
every strict upper bound on the infimum, simultaneously at all times.
Apply second countability to the open strict epigraphs in time × ℝ.
This requires no comparison of the form norms at different times.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology
noncomputable section

namespace Curvature.Heat.Parameter

variable {I D E F : Type*} [MeasurableSpace I]

/-- Measurability on fixed dense inputs suffices for arbitrary strongly
measurable inputs, with only pointwise continuity in the input. -/
theorem of_dense [Nonempty E] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {v : D → E} (hv : DenseRange v) (A : I → E → F) (hc : ∀ t, Continuous (A t))
    (hm : ∀ i, StronglyMeasurable (fun t => A t (v i)))
    {u : I → E} (hu : StronglyMeasurable u) : StronglyMeasurable (fun t => A t (u t)) := by
  classical
  induction u, hu using StronglyMeasurable.induction' with
  | const x =>
    obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp (hv x)
    refine stronglyMeasurable_of_tendsto atTop (f := fun n t => A t (y n)) (fun n => ?_)
      (tendsto_pi_nhds.mpr fun t => ((hc t).tendsto x).comp ht)
    obtain ⟨i,hi⟩ := hy n
    rw [← hi]
    exact hm i
  | @pcw f g s _ _ hs hf hg =>
    have h : StronglyMeasurable (s.piecewise (fun t => A t (f t)) (fun t => A t (g t))) :=
      hf.piecewise hs hg
    convert! h using 1
    ext t
    by_cases h : t ∈ s <;> simp [h]
  | @lim f g _ _ hf ht =>
    exact stronglyMeasurable_of_tendsto atTop hf
      (tendsto_pi_nhds.mpr fun t => ((hc t).tendsto _).comp (ht t))

variable [TopologicalSpace I] [SecondCountableTopology I] [OpensMeasurableSpace I]

theorem minimize [PseudoMetricSpace E] (J : D → I → ℝ) (hc : ∀ i, Continuous (J i))
    (m : I → ℝ) (hl : ∀ i t, m t ≤ J i t)
    (hu : ∀ t a, m t < a → ∃ i, J i t < a) (v : D → E) (z : I → E)
    (hz : ∀ t (s : ℕ → D), Tendsto (fun n => J (s n) t) atTop (𝓝 (m t)) →
      Tendsto (fun n => v (s n)) atTop (𝓝 (z t))) : StronglyMeasurable z := by
  classical
  rcases isEmpty_or_nonempty I with hI | hn
  · exact StronglyMeasurable.of_discrete
  obtain ⟨t₀⟩ := hn
  let U (i : D) := {p : I × ℝ | J i p.1 < p.2}
  obtain ⟨S,hS,hU⟩ := isOpen_iUnion_countable U (fun i =>
    isOpen_lt ((hc i).comp continuous_fst) continuous_snd)
  have he (t : I) (a : ℝ) (ha : m t < a) : ∃ i ∈ S, J i t < a := by
    obtain ⟨i,hi⟩ := hu t a ha
    have h : (t,a) ∈ ⋃ i, U i := mem_iUnion.mpr ⟨i,hi⟩
    rw [← hU] at h
    obtain ⟨j,hj,h'⟩ := mem_iUnion₂.mp h
    exact ⟨j,hj,h'⟩
  obtain ⟨i,hi,_⟩ := he t₀ _ (lt_add_one (m t₀))
  obtain ⟨w,hw⟩ := hS.exists_eq_range ⟨i,hi⟩
  have hw' (t : I) (a : ℝ) (ha : m t < a) : ∃ k, J (w k) t < a := by
    obtain ⟨j,hj,h⟩ := he t a ha
    rw [hw] at hj
    obtain ⟨k,rfl⟩ := hj
    exact ⟨k,h⟩
  have hm : Measurable m := by
    refine measurable_of_Iio fun a => ?_
    have h : m ⁻¹' Iio a = ⋃ i, (J i) ⁻¹' Iio a :=
      Set.ext fun t => by
        rw [mem_iUnion]
        exact ⟨hu t a,fun ⟨i,hi⟩ => (hl i t).trans_lt hi⟩
    rw [h]
    exact (isOpen_iUnion fun i => isOpen_Iio.preimage (hc i)).measurableSet
  have h (n : ℕ) (t : I) : ∃ k, J (w k) t < m t + (1/2:ℝ)^n :=
    hw' t _ (lt_add_of_pos_right _ (by positivity))
  let k := fun n t => Nat.find (h n t)
  have hk (n : ℕ) : Measurable (k n) :=
    measurable_find (h n) fun i => measurableSet_lt (hc _).measurable (hm.add measurable_const)
  have hv : StronglyMeasurable (fun j => v (w j)) := .of_discrete
  refine stronglyMeasurable_of_tendsto atTop (fun n => hv.comp_measurable (hk n))
    (tendsto_pi_nhds.mpr fun t => hz t (fun n => w (k n t)) ?_)
  have ht := (tendsto_const_nhds (x := m t)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => hl _ _) (fun n => (Nat.find_spec (h n t)).le)

/-- The minimization takes place in a different space for each parameter.
On the common test set the readout is independent of the parameter. -/
theorem minimize_distance [PseudoMetricSpace E] {V : I → Type*}
    [∀ t, PseudoMetricSpace (V t)]
    (J : D → I → ℝ) (hc : ∀ i, Continuous (J i))
    (v : D → E) (w : ∀ t, D → V t) (z : ∀ t, V t)
    (hd : ∀ t, ∃ s : ℕ → D, Tendsto (fun n => w t (s n)) atTop (𝓝 (z t)))
    (read : ∀ t, V t → E) (hr : ∀ t, Continuous (read t))
    (hw : ∀ t i, read t (w t i) = v i)
    (m : I → ℝ) (he : ∀ t i, J i t = dist (w t i) (z t) ^ 2 + m t) :
    StronglyMeasurable (fun t => read t (z t)) := by
  refine minimize J hc m (fun i t => ?_) (fun t a ha => ?_) v _ (fun t s hs => ?_)
  · rw [he]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · obtain ⟨s,hs⟩ := hd t
    have ht := ((hs.dist (tendsto_const_nhds (x := z t))).pow 2).add_const (m t)
    rw [dist_self,zero_pow (by decide : 2 ≠ 0),zero_add] at ht
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds ha)).exists
    exact ⟨s n,(he t (s n)).trans_lt hn⟩
  · have ht := (hs.sub_const (m t)).sqrt
    simp only [he,add_sub_cancel_right,Real.sqrt_sq dist_nonneg,sub_self,Real.sqrt_zero] at ht
    exact (((hr t).tendsto _).comp (tendsto_iff_dist_tendsto_zero.mpr ht)).congr
      fun n => hw t (s n)

end Curvature.Heat.Parameter
