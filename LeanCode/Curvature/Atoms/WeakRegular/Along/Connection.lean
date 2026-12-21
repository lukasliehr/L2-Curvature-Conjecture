import Curvature.Atoms.WeakRegular.Along.Overlap
import Curvature.Atoms.WeakRegular.Along.Within

/-!
# Connection coefficients on an ambient overlap

For `st:strategyoftheproof:weakly-regular`, the ambient metric
representatives agree as bilinear forms on the actual tangent
vectors. This supplies the within-chart transformation law even
at a cap of the ambient manifold.
-/

open Filter Set Module IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace.Overlap

open Chart

variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} [IsManifold J ∞ N] [FiniteDimensional ℝ F]
    {g : BilinearField J N} {r q p : N} {G H : F → Form F} {U W : Set F}

theorem coefficients (hG : MetricRepresentative J g r p G U)
    (hH : MetricRepresentative J g q p H W) :
    let x := extChartAt J r p
    ∀ᶠ y in 𝓝[domain J r q] x, ∀ v w, G y v w =
      H (change J r q y) (D J r q y v) (D J r q y w) := by
  intro x
  have hx := mem hG.source hH.source
  have hm : change J r q x ∈ W := by unfold x; rw [apply hG.source]; exact hH.mem
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hG.metric.isOpen.mem_nhds hG.mem),((smooth J r q).continuousOn _ hx).preimage_mem_nhdsWithin
      (hH.metric.isOpen.mem_nhds hm)] with y hy hU hW
  intro v w
  obtain ⟨z,hz,rfl⟩ := (extChartAt J r).surjOn hy.1
  have hz' : z ∈ (extChartAt J q).source := by
    have hh := hy.2
    rwa [mem_preimage,(extChartAt J r).left_inv hz] at hh
  obtain ⟨u,rfl⟩ := (chartD_invertible J hz).surjective v
  obtain ⟨v,rfl⟩ := (chartD_invertible J hz).surjective w
  rw [mem_preimage,apply hz] at hW
  rw [hG.eval hz hU,apply hz,differential hz hz',differential hz hz',hH.eval hz' hW]

theorem connection (hG : MetricRepresentative J g r p G U)
    (hH : MetricRepresentative J g q p H W) (u v : F) :
    let x := extChartAt J r p
    D J r q x (christoffel G x u v) =
      fderivWithin ℝ (D J r q) (domain J r q) x u v +
        christoffel H (extChartAt J q p) (D J r q x u) (D J r q x v) := by
  intro x
  have hx := mem hG.source hH.source
  have hm : change J r q x ∈ W := by
    unfold x
    rw [apply hG.source]
    exact hH.mem
  have he := Within.christoffel_map hG.metric hH.metric (unique J r q)
    (smooth J r q) hx hG.mem hm (coefficients hG hH)
    (closure_interior hx) (bijective hG.source hH.source).2 u v
  dsimp only at he
  rw [apply hG.source] at he
  exact he

end Curvature.Atoms.NullFace.Overlap
