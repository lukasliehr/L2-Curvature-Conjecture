import Curvature.Measure.Coarea.FoliationChart.Adapted

/-!
# Tangent directions of regular levels

`st:coarea:foliation-chart` (ii). The derivative of the subtype
inclusion carries every free coordinate direction to the corresponding
ambient coordinate vector. This identifies its range without any
dimension comparison on the tangent spaces.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea

variable {V N E M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace V M] {U : Set M} {u : M → N}
    {split : V ≃L[ℝ] N × E} {c : N}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,E)

namespace AdaptedChart

variable (A : AdaptedChart U u split)

theorem slice_image (c : N) :
    A.chart '' (A.chart.source ∩ {x | x ∈ U ∧ u x = c}) =
      A.chart.target ∩ {z | (split z).1 = c} := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,hu⟩,rfl⟩
    exact ⟨A.chart.map_source hx, (A.coordinates x hx).trans hu.2⟩
  · rintro ⟨hz,hc⟩
    have hx := A.chart.map_target hz
    refine ⟨A.chart.symm z,⟨hx,A.subset hx,?_⟩,A.chart.right_inv hz⟩
    rw [← A.coordinates _ hx,A.chart.right_inv hz]
    exact hc

theorem slice_target (c : N) :
    (A.slice c).target = {y | split.symm (c,y) ∈ A.chart.target} ∧
      IsOpen (A.slice c).target := ⟨rfl,(A.slice c).target_open⟩

variable (hS : IsEmbeddedSlice (V := V) N E {x | x ∈ U ∧ u x = c})
  (q : {x | x ∈ U ∧ u x = c})

theorem slice_atlas : letI := hS.charted
    (A.slice c).coordinates q ∈ maximalAtlas J ∞ {x | x ∈ U ∧ u x = c} := by
  letI := hS.charted
  letI := hS.manifold
  exact subset_maximalAtlas (show (A.slice c).coordinates q ∈
    atlas E {x | x ∈ U ∧ u x = c} from ⟨A.slice c,q,rfl⟩)

theorem slice_vectors (hp : q.val ∈ A.chart.source) (w : E) :
    letI := hS.charted
    mfderiv J I (Subtype.val : {x | x ∈ U ∧ u x = c} → M) q
      ((Atlas.differential (A.slice_atlas hS q) hp).symm w) =
        (Atlas.differential A.smooth hp).symm (split.symm (0,w)) := by
  letI := hS.charted
  letI := hS.manifold
  let B := A.slice c
  let ψ := B.coordinates q
  have hp' : q ∈ ψ.source := hp
  have he : A.chart ∘ (Subtype.val : {x | x ∈ U ∧ u x = c} → M) ∘ ψ.symm =ᶠ[𝓝 (ψ q)] B.insert := by
    filter_upwards [ψ.open_target.eventually_mem (ψ.map_source hp')] with y hy
    change B.chart (B.inverseParam q y) = B.insert y
    rw [B.inverseParam_apply q hy, B.chart.right_inv (show B.insert y ∈ B.chart.target from hy)]
  have hd := Atlas.coordinate_deriv (A.slice_atlas hS q) hp' A.smooth
    (f := (Subtype.val : {x | x ∈ U ∧ u x = c} → M)) hp
    (hS.inclusion_smooth.mdifferentiable (by simp) q) w
  apply (Atlas.differential A.smooth hp).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine hd.symm.trans ?_
  exact DFunLike.congr_fun (he.fderiv_eq.trans (B.hasFDerivAt_insert _).fderiv) w

theorem tangent_iff (hp : q.val ∈ A.chart.source) (v : TangentSpace I q.val) :
    letI := hS.charted
    (∃ w, mfderiv J I (Subtype.val : {x | x ∈ U ∧ u x = c} → M) q w = v) ↔
      mvfderiv I u q.val v = 0 := by
  letI := hS.charted
  letI := hS.manifold
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨z,rfl⟩ := (Atlas.differential (A.slice_atlas hS q) hp).symm.surjective w
    rw [A.slice_vectors hS q hp, ← A.differential_fst hp, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  · intro hv
    let z := split (Atlas.differential A.smooth hp v)
    have hz : z.1 = 0 := (A.differential_fst hp v).trans hv
    refine ⟨(Atlas.differential (A.slice_atlas hS q) hp).symm z.2,?_⟩
    rw [A.slice_vectors hS q hp, ← hz, Prod.mk.eta]
    dsimp only [z]
    rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

end AdaptedChart
end Curvature.Coarea
