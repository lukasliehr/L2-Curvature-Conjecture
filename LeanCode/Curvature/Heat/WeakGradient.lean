import Curvature.Heat.WeakGradient.Components
import Curvature.Heat.WeakGradient.Product
import Curvature.Heat.WeakGradient.Truncation

/-!
# The weak derivative and the closed connection energy

Lemma 22.11(5) (`st:heat-a:form-domain`). Local component regularity is
`BundleData.component_local`. Every compact smooth truncation of the
section belongs to the form domain. Recover its gradient by testing
the scalar product rule, then take the joint limit in the closed graph.
-/

open Filter MeasureTheory
open scoped Topology

namespace Curvature.Heat

private theorem TestGraph.closed_limit {ι H G : Type*} [AddCommGroup ι] [Module ℂ ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] (T : TestGraph ι H G)
    {x : H} {y : G} (u : ℕ → T.Domain)
    (hx : Tendsto (fun n => T.iota (u n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => T.gradient (u n)) atTop (𝓝 y)) :
    ∃ v : T.Domain, T.iota v = x ∧ T.gradient v = y := by
  have ht : Tendsto (fun n => (u n).val) atTop (𝓝 (WithLp.toLp 2 (x,y))) :=
    ((WithLp.prod_continuous_toLp 2 H G).tendsto (x,y)).comp (hx.prodMk_nhds hy)
  have hc : IsClosed (T.Domain : Set (WithLp 2 (H × G))) :=
    T.pair.range.isClosed_topologicalClosure
  exact ⟨⟨_,hc.mem_of_tendsto ht (.of_forall fun n => (u n).property)⟩,rfl,rfl⟩

namespace Plane.BundleData

variable (B : BundleData) {c : ℝ} (P : Comparable c)

/-- All L² weak pairs are realized by the closure of the compact test
graph. The converse is the adjoint identity on that closure. -/
theorem weak_iff (F : B.H P) (G : B.G P) :
    B.Weak P F G ↔ ∃ u : (B.testGraph P).Domain,
      (B.testGraph P).iota u = F ∧ (B.testGraph P).gradient u = G := by
  constructor
  · intro h
    choose u hu using fun n =>
      B.truncation_mem P h (Exhaustion.smooth n) (Exhaustion.compact n)
    exact (B.testGraph P).closed_limit u
      (Exhaustion.tendsto_value P F _ hu)
      (Exhaustion.tendsto_gradient P F G _ fun n =>
        B.weak_product P h (B.weak_gradient P (u n)) (Exhaustion.smooth n)
          (Exhaustion.compact n) (hu n))
  · rintro ⟨u,rfl,rfl⟩
    exact B.weak_gradient P u

end Plane.BundleData
end Curvature.Heat
