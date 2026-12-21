import Curvature.Bel.Cuts.FaceLimits.Local

/-!
# Face limits on a finite closed cut

Part 4, `st:fd021-1:face-limits`. Sum the auxiliary sequences over
the finite family of chart weights. This gives eventual equality for
a selected face and an eventual upper bound for an unselected face.
In both cases the limit is the integral over the whole closed face.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace Curvature.Bel.Cuts.Cutoff

variable {ι : Type*} [Fintype ι] {d : Data ι} (C : Cutoff d) {V : ChartPoint → ChartPoint}

/-- The selected condition is needed only for overlaps with the same
face. For an unselected index no condition on overlaps is imposed. -/
theorem face_limit (i : ι) {c : ChartPoint → ℝ} (hc : ContinuousOn c (d.W i))
    (hpos : i ∉ d.S → ∀ x ∈ d.W i, 0 ≤ c x)
    (hn : i ∈ d.S → ∀ j ∈ d.S, i ≠ j → d.σ i (d.face i ∩ d.face j) = 0) :
    ∃ T : ℕ → ℝ, (∀ᶠ m in atTop, C.b i m c ≤ T m) ∧
      Tendsto T atTop (𝓝 (∫ x in d.face i, c x ∂d.σ i)) ∧
      (i ∈ d.S → ∀ᶠ m in atTop, T m = C.b i m c) := by
  obtain ⟨n,L,hstrip,hface⟩ := C.pieces i
  choose T ht hl he using fun k => (L k).local_limit C hc hpos hn
  refine ⟨fun m => ∑ k, T k m,?_,?_,?_⟩
  · filter_upwards [hstrip] with m hm
    rw [C.b_sum L hc hm]
    exact Finset.sum_le_sum fun k _ => ht k m
  · rw [face_sum L hc hface]
    exact tendsto_finsetSum (f := T) Finset.univ fun k _ => hl k
  · intro hi
    filter_upwards [hstrip] with m hm
    rw [C.b_sum L hc hm]
    exact Finset.sum_congr rfl fun k _ => he k hi m

theorem selected_limit (hV : ContinuousOn V d.U)
    (hn : ∀ i ∈ d.S, ∀ j ∈ d.S, i ≠ j → d.σ i (d.face i ∩ d.face j) = 0)
    (i : ι) (hi : i ∈ d.S) :
    Tendsto (fun m => C.b i m (fun x => -d.action i V x)) atTop
      (𝓝 (∫ x in d.face i, -d.action i V x ∂d.σ i)) := by
  obtain ⟨T,_,ht,he⟩ := C.face_limit i (d.continuous_action i hV).neg
    (fun h => (h hi).elim) (hn i)
  exact ht.congr' (he hi)

theorem unselected_limit (hV : ContinuousOn V d.U) (i : ι) (hi : i ∉ d.S) :
    ∃ T : ℕ → ℝ, (∀ᶠ m in atTop, C.b i m (fun x => max (d.action i V x) 0) ≤ T m) ∧
      Tendsto T atTop (𝓝 (∫ x in d.face i, max (d.action i V x) 0 ∂d.σ i)) := by
  obtain ⟨T,hb,ht,_⟩ := C.face_limit i
    (c := fun x => max (d.action i V x) 0) ((d.continuous_action i hV).sup continuousOn_const)
    (fun _ _ _ => le_max_right _ _) (fun h => (hi h).elim)
  exact ⟨T,hb,ht⟩

theorem integrable_faces (hV : ContinuousOn V d.U) (i : ι) :
    IntegrableOn (fun x => -d.action i V x) (d.face i) (d.σ i) ∧
      IntegrableOn (fun x => max (d.action i V x) 0) (d.face i) (d.σ i) :=
  ⟨d.integrable_face i (d.continuous_action i hV).neg,
    d.integrable_face i ((d.continuous_action i hV).sup continuousOn_const)⟩

end Curvature.Bel.Cuts.Cutoff
