import Curvature.Geometry.ManifoldMetric
import Curvature.Geometry.CurvatureTransport

/-!
# Curvature jets on the full manifold tangent space

We compare open representatives in two possibly different chart models. A source
boundary can map into the target interior. The identity map gives independence
of the chart, including the choice of metric extension in that chart.
-/

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]

/-- An open representative of a smooth map in two extended charts. All identities
are required only on the part of the source chart lying in the manifold. -/
structure ChartRepresentative (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (Φ : M → N) (a : M) (b : N) (p : M) (f : E → F) (W : Set E) : Prop where
  isOpen : IsOpen W
  mem : extChartAt I a p ∈ W
  smooth : ContDiffOn ℝ ∞ f W
  mapsTo : ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ W →
    Φ z ∈ (extChartAt J b).source
  agrees : ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ W →
    f (extChartAt I a z) = extChartAt J b (Φ z)

variable {a p : M} {b : N} {Φ : M → N} {f : E → F} {W : Set E}

/-- The differential of a chart representative acts on the entire model space.
This is the tangent transition rule even at an included boundary point. -/
theorem ChartRepresentative.deriv [IsManifold I 1 M] [IsManifold J 1 N]
    (R : ChartRepresentative I J Φ a b p f W) {z : M}
    (hz : z ∈ (extChartAt I a).source) (hw : extChartAt I a z ∈ W)
    (hΦ : MDifferentiableAt I J Φ z) (v : TangentSpace I z) :
    fderiv ℝ f (extChartAt I a z) (chartD I a z v) =
      chartD J b (Φ z) (mfderiv I J Φ z v) := by
  have he : f ∘ (extChartAt I a) =ᶠ[𝓝 z] (extChartAt J b) ∘ Φ := by
    filter_upwards [extChartAt_source_mem_nhds' hz,
      (continuousAt_extChartAt' hz).preimage_mem_nhds (R.isOpen.mem_nhds hw)] with y hy hyw
    exact R.agrees y hy hyw
  have hα : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I a) z :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  have hβ : MDifferentiableAt J 𝓘(ℝ, F) (extChartAt J b) (Φ z) :=
    mdifferentiableAt_extChartAt (by rw [← extChartAt_source J]; exact R.mapsTo z hz hw)
  have hdf := ((R.smooth.contDiffAt (R.isOpen.mem_nhds hw)).differentiableAt
    (by simp)).mdifferentiableAt
  have hd := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ, F))
  rw [mfderiv_comp z hdf hα, mfderiv_comp z hβ hΦ, mfderiv_eq_fderiv] at hd
  exact DFunLike.congr_fun hd v

/-- All-covariant curvature evaluated in a chart and pulled back to the full
ambient tangent space. On a leaf the input is still an ambient vector. -/
def jetInChart (I : ModelWithCorners ℝ E H) (a : M) (G : E → Form E) (j : ℕ) (p : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (4 + j) => TangentSpace I p) ℝ :=
  (curvatureJet G j (extChartAt I a p)).compContinuousLinearMap (fun _ => chartD I a p)

variable [IsManifold I 1 M] [IsManifold J 1 N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {g : BilinearField I M} {h : BilinearField J N}
    {G : E → Form E} {G' : F → Form F} {U : Set E} {V : Set F}

theorem MetricRepresentative.eval (R : MetricRepresentative I g a p G U)
    {z : M} (hz : z ∈ (extChartAt I a).source) (hu : extChartAt I a z ∈ U)
    (u v : TangentSpace I z) :
    G (extChartAt I a z) (chartD I a z u) (chartD I a z v) = g z u v := by
  rw [R.agrees ⟨(extChartAt I a).map_source hz, hu⟩, chartMetric_map I g hz]

/-- Reduce a geometric pullback to the chart theorem by shrinking to a common
open neighbourhood. The differential is computed directly from `Φ`. -/
theorem ChartRepresentative.metric_pullback (R : ChartRepresentative I J Φ a b p f W)
    (A : MetricRepresentative I g a p G U) (B : MetricRepresentative J h b (Φ p) G' V)
    (hΦ : MDifferentiable I J Φ) (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v)) :
    ∃ D : Set E, extChartAt I a p ∈ (extChartAt I a).target ∩ D ∧
      MetricPullbackOn f G G' ((extChartAt I a).target ∩ D) D V := by
  let D := U ∩ (W ∩ f ⁻¹' V)
  have hD : IsOpen D := A.metric.isOpen.inter
    (R.smooth.continuousOn.isOpen_inter_preimage R.isOpen B.metric.isOpen)
  have hm : f (extChartAt I a p) ∈ V := by rw [R.agrees p A.source R.mem]; exact B.mem
  refine ⟨D, ⟨(extChartAt I a).map_source A.source, A.mem, R.mem, hm⟩,
    A.metric.mono hD inter_subset_left, B.metric, R.smooth.mono (fun _ hs => hs.2.1),
    (uniqueDiffOn_extChartAt_target a).inter hD, inter_subset_right,
    fun _ hs => hs.2.2.2, hdim, ?_⟩
  intro y hy u v
  obtain ⟨z, hz, rfl⟩ := (extChartAt I a).surjOn hy.1
  have hW := hy.2.2.1
  obtain ⟨u, rfl⟩ := (chartD_invertible I hz).surjective u
  obtain ⟨v, rfl⟩ := (chartD_invertible I hz).surjective v
  have hv : f (extChartAt I a z) ∈ V := hy.2.2.2
  rw [R.agrees z hz hW] at hv
  rw [A.eval hz hy.2.1, R.deriv hz hW (hΦ z), R.deriv hz hW (hΦ z),
    R.agrees z hz hW, B.eval (R.mapsTo z hz hW) hv, hiso]

/-- The all-ambient isometry statement of `st:fm203-1:isometry` on manifolds in
arbitrary universes. No part of the proof assumes the field equation off the side. -/
theorem ChartRepresentative.curvatureJet_map (R : ChartRepresentative I J Φ a b p f W)
    (A : MetricRepresentative I g a p G U) (B : MetricRepresentative J h b (Φ p) G' V)
    (hΦ : MDifferentiable I J Φ) (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v))
    (j : ℕ) (v : Fin (4 + j) → TangentSpace I p) :
    jetInChart I a G j p v =
      jetInChart J b G' j (Φ p) (fun i => mfderiv I J Φ p (v i)) := by
  obtain ⟨_, hp, P⟩ := R.metric_pullback A B hΦ hdim hiso
  have H := P.curvatureJet_map j hp (fun i => chartD I a p (v i))
  simp_rw [R.deriv A.source R.mem (hΦ p), R.agrees p A.source R.mem] at H
  exact H

/-- Chart and extension independence for the all-covariant curvature hierarchy,
including at manifold faces. -/
theorem MetricRepresentative.jet_eq {b : M} {G' : E → Form E} {V : Set E}
    {f : E → E} (A : MetricRepresentative I g a p G U)
    (B : MetricRepresentative I g b p G' V) (R : ChartRepresentative I I id a b p f W)
    (j : ℕ) : jetInChart I a G j p = jetInChart I b G' j p := by
  ext v
  simpa only [mfderiv_id] using!
    R.curvatureJet_map A B (mdifferentiable_id (I := I)) rfl (by intro z u v; rw [mfderiv_id]; rfl) j v

end Curvature
