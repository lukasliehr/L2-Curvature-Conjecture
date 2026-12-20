import Curvature.Harmonic.Transition.Basic

/-!
# Harmonic coordinates on the Euclidean limit

In Step 1 of `st:fd019-2:atlas`, use the same harmonic chart theorem
for sample charts and inverse limit charts. On the Euclidean space the
coordinate matrix of the ordinary inner product is precisely the given
pullback, so the gauge equations give harmonic coordinates there too.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open FixedChart (MetricField)
open RicciCoordinates (Mat part)

local notation "I" => 𝓘(ℝ, X)

theorem between_charts {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold I ∞ N] {g : BilinearField I N} {Λ : ℝ} (hg : IsRiemannian I g)
    {χ ξ : OpenPartialHomeomorph N X} (hΛ : 1 ≤ Λ)
    (hχ : χ ∈ maximalAtlas I ∞ N) (hξ : ξ ∈ maximalAtlas I ∞ N)
    (hh : HarmonicCoordinates hg χ) (hh' : HarmonicCoordinates hg ξ)
    (hc : Comparison g χ Λ) (hc' : Comparison g ξ Λ) :
    let τ := χ.symm.trans ξ
    ContDiffOn ℝ ∞ τ τ.source ∧ ∀ x ∈ τ.source,
      ‖fderiv ℝ τ x‖ ≤ Λ ∧ Equation (metricMatrix χ g) τ x := by
  intro τ
  constructor
  · apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_of_mem_maximalAtlas hξ).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono fun _ hx => hx.1) (fun _ hx => hx.2)
  · intro x hx
    have hu := harmonic_chart_map hg hΛ hχ hξ hh hh' hc hc' (χ.map_target hx.1) hx.2
    rw [χ.right_inv hx.1] at hu
    exact ⟨hu.2.1,hu.2.2.2⟩

private def unitForm : Chart.Form X := innerSL ℝ

private def euclidean : BilinearField I X := fun _ => unitForm

private theorem riemannian : IsRiemannian I euclidean := by
  have hp (x v : X) (hv : v ≠ 0) : 0 < euclidean x v v := real_inner_self_pos.mpr hv
  refine ⟨smoothMetric_iff_entries.mpr ⟨?_,?_,?_⟩,hp⟩
  · exact fun _ u v => real_inner_comm (show X from v) (show X from u)
  · intro x u v h
    by_contra hne
    have ht := hp x (u - v) (sub_ne_zero.mpr hne)
    have hz : euclidean x (u-v) = 0 := by rw [map_sub,h,sub_self]
    exact ht.ne' (DFunLike.congr_fun hz _)
  · apply (Atlas.smoothEntries_iff_preferred _).mpr
    intro x
    have he : Atlas.coefficients (chartAt X x) euclidean = fun _ => unitForm := by
      funext y
      ext u v
      change unitForm (mfderiv I I (id : X → X) y u) (mfderiv I I (id : X → X) y v) = _
      rw [mfderiv_id]
      rfl
    rw [he]
    exact contDiffAt_const

private theorem harmonic_of_gauge {ψ : OpenPartialHomeomorph X X}
    (hψ : ψ ∈ maximalAtlas I ∞ X)
    (h : ∀ y ∈ ψ.target, ∀ k, RicciCoordinates.gauge (metricMatrix ψ euclidean) k y = 0) :
    HarmonicCoordinates riemannian ψ := by
  intro i x hx
  have he : (fun y : X => y i) =ᶠ[𝓝 (ψ x)] (fun z => ψ z i) ∘ ψ.symm := by
    filter_upwards [ψ.open_target.eventually_mem (ψ.map_source hx)] with y hy
    rw [Function.comp_apply,ψ.right_inv hy]
  rw [← laplace_chart riemannian hψ hx ψ.open_source (coordinate_smooth hψ i) hx,
    ← laplace_local he]
  exact ((coordinate_metric riemannian hψ).harmonic_iff (ψ.map_source hx)).mpr
    (h _ (ψ.map_source hx)) i

universe u v
variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v} {S : Samples hg p r₀ ε A}
    {R : Realization S X} {χ : A → OpenPartialHomeomorph X X} {G : A → MetricField}

namespace Charts

variable (h : Charts R χ G)
include h

theorem domain (a b : A) : D χ a b ⊆ ball 0 (2*(r₀/10)) := by
  rw [← h.source a]
  exact fun _ hx => hx.1

theorem mapsTo (a b : A) : MapsTo (T χ a b) (D χ a b) (ball 0 (2*(r₀/10))) := by
  rw [← h.source b]
  exact fun _ hx => (χ b).map_target hx.2

private theorem atlas (a : A) : (χ a).symm ∈ maximalAtlas I ∞ X := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨contMDiffOn_iff_contDiffOn.mpr (h.inverse a),
    contMDiffOn_iff_contDiffOn.mpr (show ContDiffOn ℝ ∞ (χ a) (χ a).source by
      rw [h.source]; exact h.smooth a)⟩

private theorem matrix_eq (a : A) :
    EqOn (metricMatrix (χ a).symm euclidean) (G a) (χ a).source := by
  intro y hy
  have hy' := (h.source a).subset hy
  ext i j
  change unitForm (mfderiv I I (χ a) y (RicciCoordinates.axis i))
    (mfderiv I I (χ a) y (RicciCoordinates.axis j)) = _
  rw [mfderiv_eq_fderiv]
  change ⟪fderiv ℝ (χ a) y (RicciCoordinates.axis i),
    fderiv ℝ (χ a) y (RicciCoordinates.axis j)⟫ = _
  rw [h.pullback a y hy']
  exact RicciCoordinates.form_axis _ i j

private theorem comparison (a : A) : Comparison euclidean (χ a).symm (Real.exp ε) := by
  intro y hy v
  rw [← metric_quadratic,h.matrix_eq a hy]
  exact (h.comparable a).bounds y (S.two_subset_four (ball_subset_closedBall
    ((h.source a).subset hy))) v

private theorem harmonic (a : A) : HarmonicCoordinates riemannian (χ a).symm := by
  apply harmonic_of_gauge (h.atlas a)
  intro y hy k
  have he := (h.matrix_eq a).eventuallyEq_of_mem ((χ a).open_source.mem_nhds hy)
  have hd : RicciCoordinates.grad (metricMatrix (χ a).symm euclidean) y =
      RicciCoordinates.grad (G a) y :=
    funext fun i => DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (RicciCoordinates.axis i)
  unfold RicciCoordinates.gauge
  rw [he.eq_of_nhds,hd]
  exact h.gauge a y (S.two_subset_four (ball_subset_closedBall ((h.source a).subset hy))) k

theorem limit (a b : A) :
    MapsTo (T χ a b) (D χ a b) (ball 0 (2*(r₀/10))) ∧
    ContDiffOn ℝ ∞ (T χ a b) (D χ a b) ∧
    (∀ x ∈ D χ a b, ‖fderiv ℝ (T χ a b) x‖ ≤ Real.exp ε) ∧
    ∀ x ∈ D χ a b, Equation (G a) (T χ a b) x := by
  obtain ⟨hs,hd⟩ := between_charts riemannian (h.comparable a).lower (h.atlas a) (h.atlas b)
    (h.harmonic a) (h.harmonic b) (h.comparison a) (h.comparison b)
  refine ⟨h.mapsTo a b,hs,fun x hx => (hd x hx).1,fun x hx => ?_⟩
  unfold Equation
  rw [← h.matrix_eq a hx.1]
  exact (hd x hx).2

end Charts
end Curvature.Harmonic.Transition
