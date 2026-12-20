import Curvature.DivCurl.Vacuum.Change

/-!
# The second form in any ambient metric extension

Lemma 135.7 (`st:fm206-1:boundary-geometry`). Work only on the part
of the coordinate patch attained by the hypersurface. All derivatives
of its normal in this computation are tangential derivatives.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

open Chart Atlas Hypersurface

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)
    {p : M} {χ : OpenPartialHomeomorph M E} {a : N} {G : F → Form F} {V : Set F}

local notation "I" => 𝓘(ℝ, E)

/-- The expression for the normal derivative in extended coordinates. -/
def normalD (G : F → Form F) (f n : E → F) (x v : E) : F :=
  fderiv ℝ n x v + christoffel G (f x) (fderiv ℝ f x v) (n x)

theorem normalD_center (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (v : TangentSpace I p) :
    normalD (h.ambient.representative (j p)) (position J j χ (j p))
      (normalCoord J T χ (j p)) (χ p) (differential hχ hp v) =
    chartD J (j p) (j p) (derivativeAlong I J h.ambient.toSmoothMetric j T p v) := by
  have ha := mem_extChartAt_source («I» := J) (j p)
  rw [normalD, h.normalCoord_deriv hχ hp ha, h.position_deriv hχ hp ha,
    position_apply hp, normalCoord_apply hp]
  unfold derivativeAlong
  rw [ContinuousLinearMap.comp_apply, (chartD_invertible J ha).self_apply_inverse]
  rfl

theorem normalD_chart (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (A : MetricRepresentative J g a (j p) G V) (v : TangentSpace I p) :
    normalD G (position J j χ a) (normalCoord J T χ a) (χ p) (differential hχ hp v) =
      chartD J a (j p) (derivativeAlong I J h.ambient.toSmoothMetric j T p v) := by
  obtain ⟨_, B⟩ := h.ambient.representative_spec (j p)
  obtain ⟨φ, W, R⟩ := h.atlas (j p) (j p) a B.source A.source
  obtain ⟨D, hx, P⟩ := R.metric_pullback B A (mdifferentiable_id («I» := J)) rfl
    (by intro z u w; rw [mfderiv_id]; rfl)
  let f := position J j χ (j p)
  let n := normalCoord J T χ (j p)
  have hc : χ p ∈ patch J j χ (j p) := mem_patch hp B.source
  have ho := (h.patch_open χ (j p)).mem_nhds hc
  have hf : ContDiffAt ℝ ∞ f (χ p) := (h.position_smooth hχ _).contDiffAt ho
  have hn : ContDiffAt ℝ ∞ n (χ p) := (h.normalCoord_smooth hχ _).contDiffAt ho
  have hw : f (χ p) ∈ W := by unfold f; rw [position_apply hp]; exact R.mem
  have hφ (z : N) (hz : z ∈ (extChartAt J (j p)).source) (hu : extChartAt J (j p) z ∈ W)
      (u : TangentSpace J z) :
      fderiv ℝ φ (extChartAt J (j p) z) (chartD J (j p) z u) = chartD J a z u := by
    have H := R.deriv hz hu (mdifferentiable_id («I» := J) z) u
    rw [mfderiv_id] at H
    exact H
  have he : (fun y => fderiv ℝ φ (f y) (n y)) =ᶠ[𝓝 (χ p)] normalCoord J T χ a := by
    filter_upwards [ho, hf.continuousAt.preimage_mem_nhds (R.isOpen.mem_nhds hw)] with y hy hy'
    exact hφ _ hy.2 hy' _
  have hx' : f (χ p) ∈ (extChartAt J (j p)).target ∩ D := by
    unfold f; rw [position_apply hp]
    exact hx
  have H := P.along_change hx' (hf.differentiableAt (by simp))
    (hn.differentiableAt (by simp)) he (differential hχ hp v)
  dsimp only [f, n] at H
  rw [← normalD, h.normalD_center hχ hp, h.position_deriv hχ hp B.source, position_apply hp,
    hφ _ B.source R.mem, hφ _ B.source R.mem, R.agrees _ B.source R.mem] at H
  rw [normalD, position_apply hp, h.position_deriv hχ hp A.source]
  exact H.symm

theorem second_chart (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (A : MetricRepresentative J g a (j p) G V) (u v : E) :
    coefficients χ h.k (χ p) u v =
      -G (position J j χ a (χ p))
        (normalD G (position J j χ a) (normalCoord J T χ a) (χ p) u)
        (fderiv ℝ (position J j χ a) (χ p) v) := by
  obtain ⟨u, rfl⟩ := (differential hχ hp).surjective u
  obtain ⟨v, rfl⟩ := (differential hχ hp).surjective v
  rw [coefficients_apply hχ hp, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, h.k_apply, h.normalD_chart hχ hp A,
    h.position_deriv hχ hp A.source, position_apply hp, A.eval A.source A.mem]

end Curvature.DivCurl.MaximalVacuum
