import Curvature.Geometry.Temporal.ProperTime.Reparametrize
import Curvature.Geometry.Temporal.Regularity.Lapse

/-!
# Proper-time velocity and normal acceleration

Step 2 of `st:fd010-1:normal-velocity`. At each fixed label the positive
continuous lapse is integrated from an arbitrary reference time.
The inverse is defined on the full image and the velocity and normal
derivative use the within-derivative there, even at an included end.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ,X)

namespace Parametrization

variable (P : Parametrization I g J t F) [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] (h : Space I g J t)
    {s s₀ : ℝ}

/-- The clock speed along a product curve at a fixed label. -/
def rate (_P : Parametrization I g J t F) (x : N) (s : ℝ) := lapse I g t (F (s,x))

include h in
theorem rate_positive (x : N) : PositiveRate J (P.rate x) :=
  ⟨h.slab.lapse_continuous.comp_continuousOn (P.curve_continuous x),
    fun _ _ => h.slab.lapse_pos _⟩

/-- The actual curve written in the inverse proper-time parameter. -/
def properCurve (x : N) (s₀ u : ℝ) := F (properInverse J (P.rate x) s₀ u,x)

include h in
theorem proper_point (hs₀ : s₀ ∈ J.carrier) (hs : s ∈ J.carrier) (x : N) :
    P.properCurve x s₀ (properTime (P.rate x) s₀ s) = F (s,x) := by
  rw [properCurve,(P.rate_positive h x).inverse_time hs₀ hs]

include h in
theorem proper_velocity (hs₀ : s₀ ∈ J.carrier) (hs : s ∈ J.carrier) (x : N)
    (a : M) (ha : F (s,x) ∈ (extChartAt I a).source) :
    HasDerivWithinAt (extChartAt I a ∘ P.properCurve x s₀)
      (chartD I a (F (s,x)) (normal I g t (F (s,x))))
      (properTime (P.rate x) s₀ '' J.carrier) (properTime (P.rate x) s₀ s) := by
  have hd := (P.rate_positive h x).reparametrize hs₀ hs (P.velocity s hs x a ha)
  rw [normalVelocity,map_smul,show lapse I g t (F (s,x)) = P.rate x s from rfl,
    inv_smul_smul₀ ((P.rate_positive h x).positive _ hs).ne'] at hd
  exact hd

variable [IsManifold S ∞ N] [∀ s : J, IsManifold S ∞ (Leaf J t s)]

include P h in
theorem normal_time_derivative (hs : s ∈ J.carrier) (x : N)
    (a : M) (ha : F (s,x) ∈ (extChartAt I a).source) :
    ∃ v, HasDerivWithinAt (fun r => chartD I a (F (r,x)) (normal I g t (F (r,x)))) v
      J.carrier s := by
  let χ := chartAt X x
  have hχ : χ ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source _ _
  have hz : (s,χ x) ∈ region I J F χ a := by
    refine ⟨⟨hs,χ.map_source hx⟩,?_⟩
    simpa [inLabels,χ.left_inv hx] using ha
  obtain ⟨K,U,hm,hk,hi,ho,hr,hn⟩ := P.region_box hz
  have H := (P.normal_regular h hχ a K U hk hi ho hr).base.hasTime s hm.1 (χ x) hm.2
  have hd := H.mono_of_mem_nhdsWithin (hn _ hm.1)
  have hh := congrArg (fun y : N => fun r => chartD I a (F (r,y)) (normal I g t (F (r,y)))) (χ.left_inv hx)
  exact ⟨_,hd.congr_of_eventuallyEq_of_mem (Filter.EventuallyEq.of_eq hh.symm) hs⟩

/-- The normal is the unit tangent of the preceding proper-time curve. -/
theorem proper_acceleration (hs₀ : s₀ ∈ J.carrier) (hs : s ∈ J.carrier) (x : N) :
    (P.rate_positive h x).properD hs₀ hs h.slab.metric.toSmoothMetric
      (fun r => F (r,x)) (fun r => normal I g t (F (r,x))) =
        (P.rate x s)⁻¹ • P.timeD h (fun z => normal I g t (F z)) s x := by
  have ha := mem_extChartAt_source (I := I) (F (s,x))
  obtain ⟨v,hv⟩ := P.normal_time_derivative h hs x _ ha
  exact (P.rate_positive h x).properD_eq hs₀ hs h.slab.metric.toSmoothMetric
    (γ := fun r => F (r,x)) (Y := fun r => normal I g t (F (r,x)))
    (P.velocity s hs x _ ha) hv

include P h in
theorem lapse_mdifferentiable (hs : s ∈ J.carrier) :
    MDifferentiable S 𝓘(ℝ,ℝ) (lapse I g t ∘ ambient F s) := by
  intro x
  let χ := chartAt X x
  have hχ : χ ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source _ _
  have hc := (P.lapse_smooth h hχ s hs).contDiffAt (χ.open_target.mem_nhds (χ.map_source hx))
  apply ((hc.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas hχ hx)).mdifferentiableAt
    (by simp)).congr_of_eventuallyEq
  filter_upwards [χ.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply,ambient,inLabels,χ.left_inv hy]

include h in
theorem lapse_gradient_log (hs : s ∈ J.carrier) (x : N) :
    gradient S (P.metric s) (Real.log ∘ lapse I g t ∘ ambient F s) x =
      (P.rate x s)⁻¹ • gradient S (P.metric s) (lapse I g t ∘ ambient F s) x := by
  let f := lapse I g t ∘ ambient F s
  have hf := P.lapse_mdifferentiable h hs x
  have hp : f x ≠ 0 := (h.slab.lapse_pos _).ne'
  have hl := Real.hasDerivAt_log hp
  have he : mvfderiv S (Real.log ∘ f) x = (f x)⁻¹ • mvfderiv S f x := by
    rw [mvfderiv,mfderiv_comp _ hl.differentiableAt.mdifferentiableAt hf,
      mfderiv_eq_fderiv,hl.hasFDerivAt.fderiv]
    ext u
    change mvfderiv S f x u * (f x)⁻¹ = (f x)⁻¹ * mvfderiv S f x u
    exact mul_comm _ _
  change (P.metric s x).inverse (mvfderiv S (Real.log ∘ f) x) =
    (f x)⁻¹ • (P.metric s x).inverse (mvfderiv S f x)
  rw [he,map_smul]

theorem proper_acceleration_log (hs₀ : s₀ ∈ J.carrier) (hs : s ∈ J.carrier) (x : N)
    (hacc : P.timeD h (fun z => normal I g t (F z)) s x =
      mfderiv S I (ambient F s) x (gradient S (P.metric s) (lapse I g t ∘ ambient F s) x)) :
    (P.rate_positive h x).properD hs₀ hs h.slab.metric.toSmoothMetric
      (fun r => F (r,x)) (fun r => normal I g t (F (r,x))) =
    mfderiv S I (ambient F s) x
      (gradient S (P.metric s) (Real.log ∘ lapse I g t ∘ ambient F s) x) := by
  rw [P.proper_acceleration h hs₀ hs x,hacc,P.lapse_gradient_log h hs x,map_smul]
  rfl

end Parametrization
end Curvature.Temporal
