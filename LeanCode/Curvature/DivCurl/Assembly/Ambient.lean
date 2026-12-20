import Curvature.DivCurl.Assembly.Norms

/-!
# Continuity of the full ambient curvature length

Use one fixed model basis and a single local representative of the ambient
metric. The actual observer at each point is transported to that basis.
All four slots of curvature stay ambient, including over a boundary point.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl

open Chart Observer

section Model

variable {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι]

private theorem atSum {ι : Type*} [Fintype ι] {p : X} {f : ι → X → ℝ}
    (h : ∀ i, ContinuousAt (f i) p) : ContinuousAt (fun x => ∑ i, f i x) p :=
  tendsto_finsetSum (f := f) (a := fun i => f i p) _ (fun i _ => h i)

private theorem atProd {ι : Type*} [Fintype ι] {p : X} {f : ι → X → ℝ}
    (h : ∀ i, ContinuousAt (f i) p) : ContinuousAt (fun x => ∏ i, f i x) p :=
  tendsto_finsetProd (f := f) (a := fun i => f i p) _ (fun i _ => h i)

private theorem observer_contraction_continuousAt {G : X → Form F} {T : X → F}
    {r : ℕ} {R : X → F [×r]→L[ℝ] ℝ} {p : X} (b : Basis ι ℝ F)
    (hg : ContinuousAt G p) (ht : ContinuousAt T p) (hr : ContinuousAt R p)
    (hn : (form (G p).toBilinForm (T p)).Nondegenerate) :
    ContinuousAt (fun x => contract (form (G x).toBilinForm (T x)) b
      (R x).toMultilinearMap (R x).toMultilinearMap) p := by
  let Q : X → Matrix ι ι ℝ := fun x => LinearMap.BilinForm.toMatrix b
    (form (G x).toBilinForm (T x))
  have hQ : ContinuousAt Q p := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    simp only [Q, LinearMap.BilinForm.toMatrix_apply, form_apply, ContinuousLinearMap.toBilinForm_apply]
    exact ((hg.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((continuousAt_const.mul ((hg.clm_apply continuousAt_const).clm_apply ht)).mul
        ((hg.clm_apply continuousAt_const).clm_apply ht))
  have hd : (Q p).det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hn
  have hi : ContinuousAt (fun x => (Q x)⁻¹) p := by
    refine (continuousAt_matrix_inv (Q p) ?_).comp hQ
    simpa only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv] using
      (continuousAt_inv₀ hd)
  have he (i j : ι) : ContinuousAt (fun x => (Q x)⁻¹ i j) p :=
    continuousAt_pi.mp (continuousAt_pi.mp hi i) j
  have hR (v : Fin r → F) : ContinuousAt (fun x => R x v) p :=
    (ContinuousMultilinearMap.apply ℝ _ _ v).continuous.continuousAt.comp hr
  unfold contract
  refine atSum fun i => atSum fun j => ?_
  exact ((hR (fun k => b (i k))).mul (hR (fun k => b (j k)))).mul
    (atProd fun k => he (i k) (j k))

end Model

namespace MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)
    {p a : N} {q : M} {G : F → Form F} {U : Set F}

private theorem observer_in_chart (A : MetricRepresentative J g a p G U)
    (hs : j q ∈ (extChartAt J a).source) (hu : extChartAt J a (j q) ∈ U) :
    h.ambientLength q = Real.sqrt
      (contract (form (G (extChartAt J a (j q))).toBilinForm (chartD J a (j q) (T q)))
        (finBasis ℝ F) (curvatureJet G 0 (extChartAt J a (j q))).toMultilinearMap
          (curvatureJet G 0 (extChartAt J a (j q))).toMultilinearMap) := by
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim q
  obtain ⟨L, he⟩ := chartD_invertible J hs
  have hL (u) : L.toLinearEquiv u = chartD J a (j q) u := DFunLike.congr_fun he u
  have hm (u v) : g (j q) u v = G (extChartAt J a (j q)) (L.toLinearEquiv u) (L.toLinearEquiv v) := by
    rw [hL, hL, A.eval hs hu]
  rw [h.ambientLength_eq (h.adapted b), ← hL]
  apply congrArg Real.sqrt
  refine (h.lorentz b).observer_contract_map (P := L.toLinearEquiv)
    (h := (G (extChartAt J a (j q))).toBilinForm)
    (h.ambient.symm _) (h.unit q) hm (h.adapted b) (finBasis ℝ F) ?_
  intro v
  change h.ambient.jet 0 (j q) v =
    curvatureJet G 0 (extChartAt J a (j q)) (fun i => L.toLinearEquiv (v i))
  simp_rw [hL]
  exact h.ambient.jet_on h.atlas A 0 hs hu v

include h in
private theorem observer_nondegenerate (A : MetricRepresentative J g a p G U)
    (hs : j q ∈ (extChartAt J a).source) (hu : extChartAt J a (j q) ∈ U) :
    (form (G (extChartAt J a (j q))).toBilinForm (chartD J a (j q) (T q))).Nondegenerate := by
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim q
  have pos (v : F) (hv : v ≠ 0) : 0 < form (G (extChartAt J a (j q))).toBilinForm
      (chartD J a (j q) (T q)) v v := by
    obtain ⟨u, rfl⟩ := (chartD_invertible J hs).surjective v
    have hpos := (h.observer_ortho b).pos (v := u) fun he => hv (by rw [he, map_zero])
    simpa only [form_apply, ContinuousLinearMap.toBilinForm_apply, A.eval hs hu] using hpos
  exact ⟨fun u h₀ => by_contra fun hu => (pos u hu).ne' (h₀ u),
    fun u h₀ => by_contra fun hu => (pos u hu).ne' (h₀ u)⟩

/-- Continuity along the actual embedding, with the original ambient normal. -/
theorem continuous_ambientLength : Continuous h.ambientLength := by
  apply continuous_iff_continuousAt.mpr
  intro x
  letI := FiniteDimensional.complete ℝ F
  obtain ⟨G, U, A⟩ := h.ambient.local_extension (j x) (j x) (mem_extChartAt_source _)
  let c := extChartAt J (j x) ∘ j
  let n (q : M) := chartD J (j x) (j q) (T q)
  have hc : ContinuousAt c x := (continuousAt_extChartAt (j x)).comp h.smooth.continuous.continuousAt
  have hn : ContinuousAt n x := (h.normal_smooth (j x)).continuousOn.continuousAt
    (((isOpen_extChartAt_source (j x)).preimage h.smooth.continuous).mem_nhds A.source)
  have hg : ContinuousAt (G ∘ c) x :=
    (A.metric.smooth.continuousOn.continuousAt (A.metric.isOpen.mem_nhds A.mem)).comp (f := c) hc
  have hr : ContinuousAt (curvatureJet G 0 ∘ c) x :=
    ((A.metric.smooth_curvatureJet 0).continuousOn.continuousAt
      (A.metric.isOpen.mem_nhds A.mem)).comp (f := c) hc
  have H := observer_contraction_continuousAt (finBasis ℝ F) hg hn hr
    (h.observer_nondegenerate A A.source A.mem)
  apply (Real.continuous_sqrt.continuousAt.comp H).congr_of_eventuallyEq
  filter_upwards [h.smooth.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (j x)).mem_nhds A.source),
    hc.preimage_mem_nhds (A.metric.isOpen.mem_nhds A.mem)] with y hy hy'
  exact h.observer_in_chart A hy hy'

end MaximalVacuum
end Curvature.DivCurl
