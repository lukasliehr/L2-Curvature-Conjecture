import Curvature.Optical.Massive.Lists.Extension

/-!
# Restriction and closure for a commuting pair of projections

Use injectivity of the ambient value map to identify the fixed
subspace of its graph by a condition on values only.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology
noncomputable section

namespace Curvature.Optical.Massive.Sums
variable {V Y Z : Type*}

theorem projection_idem (i : V → Y) (P : Y → Y) (Q : V → V)
    (hi : Function.Injective i) (hp : ∀ y, P (P y) = P y) (hc : ∀ v, i (Q v) = P (i v))
    (v : V) : Q (Q v) = Q v :=
  hi ((hc (Q v)).trans ((congrArg P (hc v)).trans ((hp _).trans (hc v).symm)))

theorem projection_iff (i : V → Y) (P : Y → Y) (Q : V → V)
    (hi : Function.Injective i) (hc : ∀ v, i (Q v) = P (i v)) (v : V)
    {A B : Prop} (ha : A ↔ Q v = v) (hb : B ↔ P (i v) = i v) : A ↔ B :=
  ⟨fun h => hb.mpr ((hc v).symm.trans (congrArg i (ha.mp h))),
   fun h => ha.mpr (hi ((hc v).trans (hb.mp h)))⟩

theorem projection_closure [TopologicalSpace V] {D : Set V}
    (a : Z → V) (b : Z → Z) (A : Z → Prop) (Q : V → V)
    (hc : Continuous Q) (hd : IsClosed D) (he : ∀ v ∈ D, Q v = v)
    (hQ : ∀ f, Q (a f) = a (b f)) (hb : ∀ f, A (b f)) (ht : ∀ f, A f → a f ∈ D)
    (ha : ∀ u, ∃ f : ℕ → Z, Tendsto (fun n => a (f n)) atTop (𝓝 u)) :
    D = closure (a '' {f | A f}) := by
  apply Subset.antisymm
  · intro u hu
    obtain ⟨f,hf⟩ := ha u
    have hu' := (hc.tendsto u).comp hf
    rw [he u hu] at hu'
    exact mem_closure_of_tendsto hu' (.of_forall fun n => ⟨b (f n),hb _,(hQ _).symm⟩)
  · refine closure_minimal ?_ hd
    rintro _ ⟨f,hf,rfl⟩
    exact ht f hf

end Curvature.Optical.Massive.Sums
