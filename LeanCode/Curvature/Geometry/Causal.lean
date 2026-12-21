import Curvature.Geometry.Causal.Reparam
import Curvature.Geometry.Time.Reflect

/-!
# Inextendible causal curves and Cauchy levels

Definition 137.2(1)–(2) (`st:classical-assembly:setting`). Both orientations
are quantified in `Cauchy`. The past case uses the prescribed endpoint
test on the reversed curve. Reversal exchanges the tests, negates every
velocity, and preserves uniqueness of a hit.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Causal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {T : ∀ p : M, TangentSpace I p} {γ : ℝ → M}
    {D : Time.Domain} {boundary : Set M} {t : M → ℝ} {s : ℝ}

theorem Curve.reverse (h : Curve I g T D γ) :
    Curve I g (-T) D.reflect (fun x => γ (-x)) := by
  refine ⟨h.continuous.comp continuous_neg.continuousOn (fun _ hx => hx),?_⟩
  intro a ha b hb hab
  simpa only [neg_neg] using (h.pieces (-b) hb (-a) ha (neg_lt_neg hab)).reverse

omit [ChartedSpace H M] in
theorem lower_reverse : Lower boundary D.reflect (fun x => γ (-x)) ↔ Upper boundary D γ := by
  unfold Lower Upper
  apply or_congr
  · constructor
    · rintro ⟨a,ha,hb⟩
      refine ⟨-a,⟨ha.1,fun x hx => ?_⟩,hb⟩
      exact le_neg.mpr (ha.2 (D.neg ⟨x,hx⟩).property)
    · rintro ⟨a,ha,hb⟩
      refine ⟨-a,⟨(D.neg ⟨a,ha.1⟩).property,fun x hx => ?_⟩,by simpa only [neg_neg]⟩
      exact neg_le.mpr (ha.2 (D.negNeg ⟨x,hx⟩).property)
  · change (¬∃ p : M, Tendsto ((fun u : D => γ u.val) ∘ D.negNeg) atBot (𝓝 p)) ↔ _
    simp only [← tendsto_map'_iff, D.map_negNeg_atBot]

omit [ChartedSpace H M] in
theorem upper_reverse : Upper boundary D.reflect (fun x => γ (-x)) ↔ Lower boundary D γ := by
  unfold Lower Upper
  apply or_congr
  · constructor
    · rintro ⟨a,ha,hb⟩
      refine ⟨-a,⟨ha.1,fun x hx => ?_⟩,hb⟩
      exact neg_le.mpr (ha.2 (D.neg ⟨x,hx⟩).property)
    · rintro ⟨a,ha,hb⟩
      refine ⟨-a,⟨(D.neg ⟨a,ha.1⟩).property,fun x hx => ?_⟩,by simpa only [neg_neg]⟩
      exact le_neg.mpr (ha.2 (D.negNeg ⟨x,hx⟩).property)
  · change (¬∃ p : M, Tendsto ((fun u : D => γ u.val) ∘ D.negNeg) atTop (𝓝 p)) ↔ _
    simp only [← tendsto_map'_iff, D.map_negNeg_atTop]

omit [ChartedSpace H M] in
theorem inextendible_reverse :
    Inextendible boundary D.reflect (fun x => γ (-x)) ↔ Inextendible boundary D γ :=
  ⟨fun h => ⟨upper_reverse.mp h.upper, lower_reverse.mp h.lower⟩,
   fun h => ⟨lower_reverse.mpr h.upper, upper_reverse.mpr h.lower⟩⟩

omit [TopologicalSpace M] [ChartedSpace H M] in
theorem unique_reverse :
    (∃! u : D.reflect, t (γ (-u.val)) = s) ↔ ∃! u : D, t (γ u.val) = s := by
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨D.negNeg u,hu,fun x hx => ?_⟩
    have he := h (D.neg x) (by simpa using hx)
    simpa using congrArg D.negNeg he
  · rintro ⟨u,hu,h⟩
    refine ⟨D.neg u,by simpa using hu,fun x hx => ?_⟩
    simpa using congrArg D.neg (h (D.negNeg x) hx)

/-- Every inextendible future or past causal curve meets the full level
at exactly one parameter. -/
def Cauchy (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (T : ∀ p : M, TangentSpace I p) (boundary : Set M) (t : M → ℝ) (s : ℝ) : Prop :=
  ∀ (D : Time.Domain) (γ : ℝ → M),
    (Curve I g T D γ ∧ Inextendible boundary D γ) ∨
    (Curve I g (-T) D γ ∧ Inextendible boundary D.reflect (fun x => γ (-x))) →
      ∃! u : D, t (γ u.val) = s

theorem Cauchy.future (h : Cauchy I g T boundary t s) (hc : Curve I g T D γ)
    (hi : Inextendible boundary D γ) : ∃! u : D, t (γ u.val) = s :=
  h D γ (.inl ⟨hc,hi⟩)

theorem Cauchy.of_future (h : ∀ (D : Time.Domain) (γ : ℝ → M),
    Curve I g T D γ → Inextendible boundary D γ → ∃! u : D, t (γ u.val) = s) :
    Cauchy I g T boundary t s := by
  rintro D γ (⟨hc,hi⟩|⟨hc,hi⟩)
  · exact h D γ hc hi
  apply unique_reverse.mp
  exact h _ _ (by simpa only [neg_neg] using hc.reverse) hi

end Curvature.Causal
