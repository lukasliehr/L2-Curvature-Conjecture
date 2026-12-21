import Curvature.Geometry.Current.Tangent
import Curvature.Geometry.VectorFields

/-!
# Vector commutators on relative open subsets

In a boundary chart the bracket uses the derivative within the model
range. The same derivative is computed from every smooth vector
representative, also in transverse directions.
-/

open Filter Module Set IsManifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cartan
open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {p a : M} {U W D D' : Set E} {O : Set M}
    {X Y Z : ∀ q : M, TangentSpace I q} {G : E → Form E} {X' Y' Z' : E → E}

def VectorSmoothOn (I : ModelWithCorners ℝ E H) (X : ∀ q : M, TangentSpace I q) (O : Set M) :=
  ∀ p ∈ O, ∀ a, p ∈ (extChartAt I a).source → ∃ Y D, VectorRepresentative I X a p Y D

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)

def cov (hg : SmoothMetric I g) (X Y : ∀ q : M, TangentSpace I q) (p : M) :=
  hg.vectorDerivative Y p (X p)

include ha in
theorem vector_eval (hY : VectorSmoothOn I Y O) (hp : p ∈ O)
    (A : MetricRepresentative I g a p G U) (C : VectorRepresentative I Y a p Y' D)
    (u : TangentSpace I p) :
    chartD I a p (hg.vectorDerivative Y p u) =
      fderiv ℝ Y' (extChartAt I a p) (chartD I a p u) +
        christoffel G (extChartAt I a p) (chartD I a p u) (Y' (extChartAt I a p)) := by
  obtain ⟨_,hP⟩ := hg.representative_spec p
  obtain ⟨_,_,R⟩ := ha p p a hP.source A.source
  obtain ⟨_,_,B⟩ := hY p hp p hP.source
  have he : hg.vectorDerivative Y p u = vectorDerivativeInChart I a G Y p u := by
    simpa only [mfderiv_id] using! R.vectorDerivative_map hP A (mdifferentiable_id (I := I)) rfl
      (by intro z v w; rw [mfderiv_id]; rfl) B C (by intro z; rw [mfderiv_id]; rfl) u
  rw [he,C.vectorDerivativeInChart_apply A.source,(chartD_invertible I A.source).self_apply_inverse]

set_option backward.isDefEq.respectTransparency false in
theorem torsion (X Y : ∀ q : M, TangentSpace I q) (p : M) :
    cov hg X Y p - cov hg Y X p = mlieBracket I X Y p := by
  obtain ⟨_,hP⟩ := hg.representative_spec p
  have ht := mem_extChartAt_target (I := I) p
  have hs : (range I : Set E) =ᶠ[𝓝 (extChartAt I p p)] (extChartAt I p).target :=
    (extChartAt_target_eventuallyEq (I := I) (x := p)).symm
  have hX := Current.entry_eq_pullback X p
  have hY := Current.entry_eq_pullback Y p
  rw [← mlieBracketWithin_univ,mlieBracketWithin_apply,preimage_univ,univ_inter,
    lieBracketWithin_congr_set hs]
  simp only [lieBracketWithin_eq]
  rw [← fderivWithin_congr hX (hX ht),← fderivWithin_congr hY (hY ht),← hX ht,← hY ht,
    vectorEntry_apply (mem_extChartAt_source p),vectorEntry_apply (mem_extChartAt_source p)]
  apply (chartD_invertible I hP.source).injective
  change chartD I p p _ = chartD I p p ((chartD I p p).inverse _)
  rw [(chartD_invertible I hP.source).self_apply_inverse,map_sub,cov,cov,
    Current.tangent_derivative_apply,Current.tangent_derivative_apply,
    hP.metric.christoffel_symm hP.mem,add_sub_add_right_eq_sub]

include ha in
theorem cov_rep (ho : IsOpen O) (hp : p ∈ O) (hY : VectorSmoothOn I Y O)
    (A : MetricRepresentative I g a p G U) (B : VectorRepresentative I X a p X' D)
    (C : VectorRepresentative I Y a p Y' D') :
    ∃ V, VectorRepresentative I (cov hg X Y) a p (vectorDeriv (christoffel G) X' Y') V := by
  letI := FiniteDimensional.complete ℝ E
  let e := extChartAt I a
  have ht : ∀ᶠ z in 𝓝[e.target] e p, e.symm z ∈ O := by
    have hc : ContinuousWithinAt e.symm e.target (e p) :=
      continuousOn_extChartAt_symm _ (e p) (e.map_source A.source)
    exact hc.eventually (ho.eventually_mem (by rwa [e.left_inv A.source]))
  obtain ⟨V,hV,hv,hpV⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp ht)
  let L := U ∩ D ∩ D' ∩ V
  have hL : IsOpen L := ((A.metric.isOpen.inter B.isOpen).inter C.isOpen).inter hv
  refine ⟨L,hL,⟨⟨⟨A.mem,B.mem⟩,C.mem⟩,hpV⟩,
    contDiffOn_vectorDeriv hL (A.metric.smooth_christoffel.mono fun _ hx => hx.1.1.1)
      (B.smooth.mono fun _ hx => hx.1.1.2) (C.smooth.mono fun _ hx => hx.1.2),?_⟩
  intro z hz
  obtain ⟨q,hq,rfl⟩ := (extChartAt I a).surjOn hz.1
  have hqO : q ∈ O := by
    have H := hV hz.2.2 hz.1
    rwa [e.left_inv hq] at H
  have A' : MetricRepresentative I g a q G U := ⟨hq,hz.2.1.1.1,A.metric,A.agrees⟩
  have C' : VectorRepresentative I Y a q Y' D' := ⟨C.isOpen,hz.2.1.2,C.smooth,C.agrees⟩
  rw [vectorEntry_apply hq,cov,vector_eval ha hg hY hqO A' C',vectorDeriv,
    B.eval hq hz.2.1.1.2]

include ha in
theorem cov_smooth (ho : IsOpen O) (hX : VectorSmoothOn I X O) (hY : VectorSmoothOn I Y O) :
    VectorSmoothOn I (cov hg X Y) O := by
  intro p hp a hs
  obtain ⟨G,U,A⟩ := hg.local_extension p a hs
  obtain ⟨_,_,B⟩ := hX p hp a hs
  obtain ⟨_,_,C⟩ := hY p hp a hs
  exact ⟨_,cov_rep ha hg ho hp hY A B C⟩

include ha in
theorem cov_eval (hY : VectorSmoothOn I Y O) (hp : p ∈ O) (A : MetricRepresentative I g a p G U)
    (B : VectorRepresentative I X a p X' D) (C : VectorRepresentative I Y a p Y' D') :
    chartD I a p (cov hg X Y p) = vectorDeriv (christoffel G) X' Y' (extChartAt I a p) := by
  rw [cov,vector_eval ha hg hY hp A C,vectorDeriv,B.eval A.source B.mem]

include ha in
theorem mixed_commutator (ho : IsOpen O) (hp : p ∈ O) (hX : VectorSmoothOn I X O)
    (hY : VectorSmoothOn I Y O) (hZ : VectorSmoothOn I Z O) :
    hg.mixed p (X p) (Y p) (Z p) =
      cov hg X (cov hg Y Z) p - cov hg Y (cov hg X Z) p - cov hg (mlieBracket I X Y) Z p := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨U,A⟩ := hg.representative_spec p
  obtain ⟨X',_,B⟩ := hX p hp p A.source
  obtain ⟨Y',_,C⟩ := hY p hp p A.source
  obtain ⟨Z',_,D⟩ := hZ p hp p A.source
  obtain ⟨_,E₁⟩ := cov_rep ha hg ho hp hZ A C D
  obtain ⟨_,E₂⟩ := cov_rep ha hg ho hp hZ A B D
  have he : chartD I p p (mlieBracket I X Y p) = lieBracket ℝ X' Y' (extChartAt I p p) := by
    rw [← torsion hg,map_sub,cov_eval ha hg hY hp A B C,cov_eval ha hg hX hp A C B]
    exact A.metric.torsion_free A.mem _ _
  apply (chartD_invertible I A.source).injective
  rw [hg.mixed_eq ha A,map_sub,map_sub,cov_eval ha hg (cov_smooth ha hg ho hY hZ) hp A B E₁,
    cov_eval ha hg (cov_smooth ha hg ho hX hZ) hp A C E₂,
    cov,vector_eval ha hg hZ hp A D,he,
    ← B.eval A.source B.mem,← C.eval A.source C.mem,← D.eval A.source D.mem]
  exact curvatureOp_eq_commutator
    ((A.metric.smooth_christoffel.contDiffAt (A.metric.isOpen.mem_nhds A.mem)).differentiableAt
      (by simp))
    ((B.smooth.contDiffAt (B.isOpen.mem_nhds B.mem)).differentiableAt (by simp))
    ((C.smooth.contDiffAt (C.isOpen.mem_nhds C.mem)).differentiableAt (by simp))
    ((D.smooth.contDiffAt (D.isOpen.mem_nhds D.mem)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))

end Curvature.Cartan
