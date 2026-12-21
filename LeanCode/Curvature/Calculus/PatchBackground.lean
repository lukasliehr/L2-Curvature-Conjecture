import Curvature.Calculus.IntervalValues
import Curvature.Calculus.PiecewiseIntegral

/-!
# Compact neighborhoods and interval estimates for cap patches

Part 18, `st:global-maximal:placed-patch:background`.

* (1) `Metric.isCompact_iff_isClosed_bounded` and
  `FiniteDimensional.proper_real` apply to closed balls and bounded
  boxes. The closed image and first-exit lemmas use
  `IsCompact.image_of_continuousOn`, `IsCompact.isClosed`,
  `isCompact_iff_compactSpace`, `IsClosed.isCompact` and
  `IsCompact.exists_isMinOn`. For the two closed comparison loci
  use `isClosed_le` and `IsClosed.union`.
* (2) `Piecewise.piecewise_integral` gives the zero-at-cuts derivative,
  its integral and the displacement bound. `interval_values` works
  directly on a closed interval subtype. The lemmas below record
  order, restrictions, splitting, scaling and endpoint changes for
  the same oriented integrals, including singleton intervals.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Curvature.Patch

theorem closed_image {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Y] [T2Space Y] {s : Set E} {f : E → Y}
    (hs : IsClosed s) (hb : Bornology.IsBounded s) (hf : ContinuousOn f s) :
    IsCompact s ∧ IsCompact (f '' s) ∧ IsClosed (f '' s) := by
  letI := FiniteDimensional.proper_real E
  have hc := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hs,hb⟩
  have hi := hc.image_of_continuousOn hf
  exact ⟨hc,hi,hi.isClosed⟩

theorem first_exit {Y : Type*} [TopologicalSpace Y] {γ : ℝ → Y} {a b : ℝ} {D : Set Y}
    (hγ : ContinuousOn γ (Icc a b)) (ho : IsOpen D) (ha : γ a ∈ D)
    (hx : ∃ t ∈ Icc a b, γ t ∉ D) :
    ∃ t ∈ Ioc a b, γ t ∉ D ∧ MapsTo γ (Ico a t) D ∧ γ t ∈ closure D := by
  let K := Icc a b
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : Continuous (K.restrict γ) := continuousOn_iff_continuous_restrict.mp hγ
  have hk : IsCompact (K.restrict γ ⁻¹' Dᶜ) := (ho.isClosed_compl.preimage hc).isCompact
  obtain ⟨s,hs,hs'⟩ := hx
  obtain ⟨t,ht,hmin⟩ := hk.exists_isMinOn
    (show (K.restrict γ ⁻¹' Dᶜ).Nonempty from ⟨⟨s,hs⟩,hs'⟩)
    (continuous_subtype_val (p := fun s => s ∈ K)).continuousOn
  have hne : a < t.val := t.property.1.lt_of_ne (fun he => ht (show γ t.val ∈ D from he ▸ ha))
  have hm : MapsTo γ (Ico a t.val) D := by
    intro r hr
    by_contra hn
    have hr' : r ∈ K := ⟨hr.1,hr.2.le.trans t.property.2⟩
    exact hr.2.not_ge (hmin (show (⟨r,hr'⟩ : K) ∈ K.restrict γ ⁻¹' Dᶜ from hn))
  refine ⟨t.val,⟨hne,t.property.2⟩,ht,hm,?_⟩
  apply ((hγ _ t.property).mono (show Ico a t.val ⊆ Icc a b from
    fun _ h => ⟨h.1,h.2.le.trans t.property.2⟩)).mem_closure _ hm
  rw [closure_Ico hne.ne]
  exact right_mem_Icc.mpr hne.le

variable {u v s : ℝ} {f g : ℝ → ℝ}

theorem split (hs : s ∈ Icc u v) (hf : IntervalIntegrable f volume u v) :
    IntervalIntegrable f volume u s ∧ IntervalIntegrable f volume s v ∧
      (∫ x in u..s, f x) + (∫ x in s..v, f x) = ∫ x in u..v, f x := by
  have h₁ := hf.mono_set (show uIcc u s ⊆ uIcc u v by
    rw [uIcc_of_le hs.1,uIcc_of_le (hs.1.trans hs.2)]
    exact Icc_subset_Icc_right hs.2)
  have h₂ := hf.mono_set (show uIcc s v ⊆ uIcc u v by
    rw [uIcc_of_le hs.2,uIcc_of_le (hs.1.trans hs.2)]
    exact Icc_subset_Icc_left hs.1)
  exact ⟨h₁,h₂,intervalIntegral.integral_add_adjacent_intervals h₁ h₂⟩

theorem change_endpoints (hf : IntervalIntegrable f volume u v) (h : EqOn f g (uIoo u v)) :
    IntervalIntegrable g volume u v ∧ (∫ t in u..v, g t) = ∫ t in u..v, f t :=
  ⟨hf.congr_uIoo h,intervalIntegral.integral_congr_uIoo h.symm⟩

theorem constant_bound (hu : u ≤ v) (hf : ContinuousOn f (Icc u v)) {c : ℝ}
    (hc : ∀ t ∈ Ioo u v, f t ≤ c) :
    (∫ t in u..v, f t) ≤ (v-u)*c := by
  have hi : IntervalIntegrable f volume u v := ContinuousOn.intervalIntegrable (by
    rwa [uIcc_of_le hu])
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hu hi intervalIntegrable_const hc

theorem displacement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : ℝ → E} {t : ℕ → ℝ} {N : ℕ} (h₀ : t 0 = u) (hN : t N = v)
    (ht : ∀ i < N, t i < t (i+1)) (hw : ∀ i < N, ContDiffOn ℝ 1 w (Icc (t i) (t (i+1))))
    (hu : u ≤ v) (hf : IntervalIntegrable f volume u v) {m : ℝ} (hm : 0 ≤ m)
    (hl : ∀ x ∈ Ioo u v, m * ‖Piecewise.derivative w t N x‖ ≤ f x) :
    m * ‖w v - w u‖ ≤ ∫ x in u..v, f x := by
  obtain ⟨hi,_,hb⟩ := Piecewise.piecewise_integral h₀ hN ht hw
  have hg := (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr hi.norm
  refine (mul_le_mul_of_nonneg_left hb hm).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hu (hg.const_mul m) hf hl

end Curvature.Patch
