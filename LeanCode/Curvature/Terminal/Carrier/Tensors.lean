import Curvature.Terminal.Carrier.Space

/-!
# Both leaf tensors on the copy

For `cont:copy`. The metric in common labels and the lapse determine the
second fundamental form through the metric evolution equation. This gives
the comparison map between the original and the copied spacetime.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Terminal.Carrier

open Harmonic (X metricMatrix)
open Temporal (Leaf Parametrization Space inclusion)

local notation "S" => 𝓘(ℝ,X)

private theorem ext_matrix {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold S ∞ N]
    {f k : BilinearField S N}
    (h : ∀ χ ∈ maximalAtlas S ∞ N, ∀ y ∈ χ.target, ∀ i j,
      metricMatrix χ f y i j = metricMatrix χ k y i j) : f = k := by
  funext p
  let χ := chartAt X p
  have hχ : χ ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas p
  have hp : p ∈ χ.source := mem_chart_source _ _
  have he : (f p).toBilinForm = (k p).toBilinForm := by
    apply LinearMap.BilinForm.ext_basis (Atlas.coordinateBasis hχ hp Initial.basis)
    intro i j
    have hh := h χ hχ _ (χ.map_source hp) i j
    rw [metricMatrix,metricMatrix,Matrix.of_apply,Matrix.of_apply,
      Atlas.coefficients_apply hχ hp,Atlas.coefficients_apply hχ hp] at hh
    simpa only [ContinuousLinearMap.toBilinForm_apply,Atlas.coordinateBasis_apply,
      Initial.basis,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,
      Sobolev.axis] using hh
  ext u v
  exact congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace S p) => B u v) he

variable {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
    [FiniteDimensional ℝ E'] [IsManifold I' ∞ M']
    {J : Time.Domain} {t : M → ℝ} {u : M' → ℝ} {g : BilinearField I M} {f : BilinearField I' M'}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J, ChartedSpace X (Leaf J u s)] [∀ s : J, IsManifold S ∞ (Leaf J u s)]
    {L : Type*} [TopologicalSpace L] [ChartedSpace X L] [IsManifold S ∞ L]
    {F : ℝ × L → M} {G : ℝ × L → M'}

/-- Two labelled products with the same metrics and lapse have the same
second fundamental forms. -/
theorem second_of_metric (h : Space I g J t) (k : Space I' f J u)
    (P : Parametrization I g J t F) (Q : Parametrization I' f J u G)
    (hm : ∀ s : J, Q.metric s.val = P.metric s.val)
    (hl : ∀ (s : J) x, lapse I' f u (G (s.val,x)) = lapse I g t (F (s.val,x))) (s : J) :
    Q.second k s.val = P.second h s.val := by
  apply ext_matrix
  intro χ hχ y hy i j
  let z : Temporal.Model := (s.val,y)
  have hz : z ∈ J.carrier ×ˢ χ.target := ⟨s.property,hy⟩
  have hG (r : ℝ) (hr : r ∈ J.carrier) : Q.G χ (r,y) i j = P.G χ (r,y) i j :=
    congrArg (fun B => metricMatrix χ B y i j) (hm ⟨r,hr⟩)
  have hp := (P.metric_time h hχ hz i j).congr
    (f₁ := fun r => Q.G χ (r,y) i j) hG (hG _ s.property)
  have hq := Q.metric_time k hχ hz i j
  have he := (J.uniqueDiff s.val s.property).eq_deriv _ hq hp
  have hn : Q.n χ z = P.n χ z := hl s (χ.symm y)
  rw [hn] at he
  have hpos : 0 < P.n χ z := h.slab.lapse_pos _
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hpos.ne') he

variable {N : Type*} (e : N ≃ M)

attribute [local instance] leafCharts leafManifold

section Product

variable (h : Space I g J t) (P : Parametrization I g J t F)

theorem label_second (s : J) :
    (parametrization e h P).second (space e h) s.val = P.second h s.val := by
  refine second_of_metric h (space e h) P (parametrization e h P)
    (label_metric e P (parametrization e h P)) (fun r x => ?_) s
  rw [lapse_map e h.slab.metric h.atlas h.slab.clock,Function.comp_apply,back_apply_symm]

include h in
theorem leaf_metric (s : J) :
    inducedField S S (leafDiffeo e s) (inducedField S I (inclusion J t s) g) =
      inducedField S I (inclusion J (t ∘ back e) s) (metric e g) := by
  funext p
  have hc : inclusion J t s ∘ leafDiffeo e s = back e ∘ inclusion J (t ∘ back e) s := rfl
  have h₁ := mfderiv_comp p ((h.slab.smooth s).mdifferentiable (by simp) _)
    ((leafDiffeo e s).mdifferentiable (by simp) p)
  have h₂ := mfderiv_comp p ((back_smooth (I := I) e).mdifferentiable (by simp) _)
    (((space e h).slab.smooth s).mdifferentiable (by simp) p)
  rw [hc] at h₁
  have hd := h₁.symm.trans h₂
  ext v w
  rw [inducedField_apply,inducedField_apply,inducedField_apply,metric_apply]
  have hv (v : TangentSpace S p) := DFunLike.congr_fun hd v
  exact congrArg₂ (fun a b => g (back e p.val) a b) (hv v) (hv w)

include P in
theorem leaf_second (s : J) :
    inducedField S S (leafDiffeo e s) (h.spacelike s).k = ((space e h).spacelike s).k := by
  let Q := parametrization e h P
  let D := space e h
  have he : leafDiffeo e s ∘ Q.map s = P.map s :=
    funext fun x => Subtype.ext (back_apply_symm e (F (s.val,x)))
  apply IsometricPullback.induced_injective (Q.diffeo D s)
  change inducedField S S (Q.map s) (inducedField S S (leafDiffeo e s) _) =
    inducedField S S (Q.map s) (D.spacelike s).k
  rw [IsometricPullback.induced_comp (Q.map_smooth D s) (leafDiffeo e s).contMDiff,he,
    ← P.second_pullback h,← Q.second_pullback D]
  exact (label_second e h P s).symm

/-- The full identification of the copied spacetime with the original one. -/
def cutMap : h.CutMap (space e h) :=
  ⟨0,id,fun _ => (zero_add _).symm,back e,(back e).isEmbedding,leafDiffeo e,fun _ _ => rfl,
    leaf_metric e h,leaf_second e h P⟩

end Product

end Curvature.Terminal.Carrier
