import Curvature.Geometry.Connection

/-!
# Covariant derivatives on a parameter curve

For `st:fd010-1:normal-regularity`, the chain rule on the actual side
of the curve transports the component derivatives. The second derivative
of the chart transition cancels with the inhomogeneous connection term.
This gives chart independence directly at either included time end.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {A : Set ℝ} {s : ℝ} {a b : M} {γ : ℝ → M}
    {Y : ∀ r, TangentSpace I (γ r)} {u v : E}

/-- Components of an ambient section along a curve. -/
def alongCoords (I : ModelWithCorners ℝ E H) (a : M) (γ : ℝ → M)
    (Y : ∀ r, TangentSpace I (γ r)) (r : ℝ) := chartD I a (γ r) (Y r)

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

/-- Covariant differentiation in the parameter of a curve. The primary
chart in the definition can be replaced by any chart containing γ(s). -/
def alongD (hg : SmoothMetric I g) (γ : ℝ → M) (Y : ∀ r, TangentSpace I (γ r))
    (A : Set ℝ) (s : ℝ) : TangentSpace I (γ s) :=
  let p := γ s
  (chartD I p p).inverse
    (derivWithin (alongCoords I p γ Y) A s +
      christoffel (hg.representative p) (extChartAt I p p)
        (derivWithin (extChartAt I p ∘ γ) A s) (alongCoords I p γ Y s))

variable {G K : E → Form E} {U V : Set E}

theorem alongD_chart (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M))
    (hG : MetricRepresentative I g a (γ s) G U)
    (hs : s ∈ A) (hu : UniqueDiffWithinAt ℝ A s) (hγ : ContinuousWithinAt γ A s)
    (hd : HasDerivWithinAt (extChartAt I a ∘ γ) u A s)
    (hY : HasDerivWithinAt (alongCoords I a γ Y) v A s) :
    chartD I a (γ s) (alongD hg γ Y A s) =
      v + christoffel G (extChartAt I a (γ s)) u (alongCoords I a γ Y s) := by
  let p := γ s
  let y := extChartAt I a p
  let w := alongCoords I a γ Y s
  obtain ⟨_,hK⟩ := hg.representative_spec p
  obtain ⟨f,W,R⟩ := ha p a p hG.source hK.source
  obtain ⟨D,hp,P⟩ := R.metric_pullback hG hK (mdifferentiable_id (I := I)) rfl
    (by intro z v w; rw [mfderiv_id]; rfl)
  have he : ∀ᶠ r in 𝓝[A] s, γ r ∈ (extChartAt I a).source ∧ extChartAt I a (γ r) ∈ W :=
    (hγ.eventually (extChartAt_source_mem_nhds' hG.source)).and
      (hd.continuousWithinAt.eventually (R.isOpen.mem_nhds R.mem))
  have hf := ((P.contDiffAt hp).differentiableAt (by simp)).hasFDerivAt
  have hf' := ((P.contDiffAt_fderiv hp).differentiableAt (by simp)).hasFDerivAt
  have hv : HasDerivWithinAt (extChartAt I p ∘ γ) (fderiv ℝ f y u) A s := by
    refine (hf.comp_hasDerivWithinAt s hd).congr_of_eventuallyEq_of_mem ?_ hs
    exact he.mono fun r hr => (R.agrees _ hr.1 hr.2).symm
  have hmap (z) (hz : z ∈ (extChartAt I a).source) (hw : extChartAt I a z ∈ W)
      (Z : TangentSpace I z) :
      fderiv ℝ f (extChartAt I a z) (chartD I a z Z) = chartD I p z Z := by
    simpa only [mfderiv_id] using! R.deriv hz hw (mdifferentiable_id (I := I) z) Z
  have hw : HasDerivWithinAt (alongCoords I p γ Y)
      (fderiv ℝ (fderiv ℝ f) y u w + fderiv ℝ f y v) A s := by
    have hk : HasDerivWithinAt (fun r => fderiv ℝ f (extChartAt I a (γ r)))
        (fderiv ℝ (fderiv ℝ f) y u) A s := hf'.comp_hasDerivWithinAt s hd
    have H := hk.clm_apply hY
    refine H.congr_of_eventuallyEq_of_mem ?_ hs
    exact he.mono fun r hr => (hmap _ hr.1 hr.2 (Y r)).symm
  have hq : fderiv ℝ f y w = alongCoords I p γ Y s := hmap _ hG.source R.mem _
  apply (P.invertible hp).injective
  rw [hmap _ hG.source R.mem,map_add,P.christoffel_map hp,R.agrees p hG.source R.mem]
  change chartD I p p ((chartD I p p).inverse _) = fderiv ℝ f y v +
    (fderiv ℝ (fderiv ℝ f) y u w +
      christoffel _ (extChartAt I p p) (fderiv ℝ f y u) (fderiv ℝ f y w))
  rw [(chartD_invertible I hK.source).self_apply_inverse,hv.derivWithin hu,hw.derivWithin hu,hq]
  abel

theorem alongD_change (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M))
    (hG : MetricRepresentative I g a (γ s) G U) (hK : MetricRepresentative I g b (γ s) K V)
    (hs : s ∈ A) (hu : UniqueDiffWithinAt ℝ A s) (hγ : ContinuousWithinAt γ A s)
    (h₁ : HasDerivWithinAt (extChartAt I a ∘ γ) u A s)
    (h₂ : HasDerivWithinAt (alongCoords I a γ Y) v A s)
    {u' v' : E} (h₃ : HasDerivWithinAt (extChartAt I b ∘ γ) u' A s)
    (h₄ : HasDerivWithinAt (alongCoords I b γ Y) v' A s) :
    (chartD I a (γ s)).inverse
      (v + christoffel G (extChartAt I a (γ s)) u (alongCoords I a γ Y s)) =
    (chartD I b (γ s)).inverse
      (v' + christoffel K (extChartAt I b (γ s)) u' (alongCoords I b γ Y s)) := by
  rw [← alongD_chart hg ha hG hs hu hγ h₁ h₂,← alongD_chart hg ha hK hs hu hγ h₃ h₄,
    (chartD_invertible I hG.source).inverse_apply_self,
    (chartD_invertible I hK.source).inverse_apply_self]

end Curvature.Temporal
