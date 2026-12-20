import Curvature.Measure.Divergence.Weight
import Curvature.Geometry.Connection

/-!
# Within-chart divergence up to the boundary

Part 6, Definition 30.6 (`st:coarea:conventions`), item C1.
The local extension of the vector is C¹. Its derivatives, the derivative
of the transition and the Christoffel operator all act on the full
ambient vector space, including at a face.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Coarea

open Chart

variable {E M H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {p a a' : M} {X : ∀ p : M, TangentSpace I p} {Y Y' : E → E}
    {U U' W V V' : Set E}

/-- Smoothness within a chart by an actual open extension, at any
finite order or infinity. -/
def ExtendsAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ∞ω) (s : Set E) (x : E) (f : E → F) : Prop :=
  ∃ (g : E → F) (D : Set E), IsOpen D ∧ x ∈ D ∧ ContDiffOn ℝ k g D ∧ EqOn g f (s ∩ D)

/-- One C¹ representative of the vector components near the specified point. -/
structure FieldRep (I : ModelWithCorners ℝ E H) (X : ∀ p : M, TangentSpace I p)
    (a p : M) (Y : E → E) (U : Set E) : Prop where
  isOpen : IsOpen U
  mem : extChartAt I a p ∈ U
  regular : ContDiffOn ℝ 1 Y U
  agrees : EqOn Y (vectorEntry I a X) ((extChartAt I a).target ∩ U)

def IsC1Field (I : ModelWithCorners ℝ E H) (X : ∀ p : M, TangentSpace I p) : Prop :=
  ∀ p a, p ∈ (extChartAt I a).source → ∃ Y U, FieldRep I X a p Y U

theorem FieldRep.eval (A : FieldRep I X a p Y U) {z : M}
    (hz : z ∈ (extChartAt I a).source) (hu : extChartAt I a z ∈ U) :
    Y (extChartAt I a z) = chartD I a z (X z) :=
  (A.agrees ⟨(extChartAt I a).map_source hz, hu⟩).trans (vectorEntry_apply hz X)

theorem FieldRep.deriv (A : FieldRep I X a p Y U) (hp : p ∈ (extChartAt I a).source) :
    fderivWithin ℝ (vectorEntry I a X) (extChartAt I a).target (extChartAt I a p) =
      fderiv ℝ Y (extChartAt I a p) := by
  have he : Y =ᶠ[𝓝[(extChartAt I a).target] (extChartAt I a p)] vectorEntry I a X := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (A.isOpen.mem_nhds A.mem)] with y hy hu
    exact A.agrees ⟨hy, hu⟩
  have hx := (extChartAt I a).map_source hp
  rw [← he.fderivWithin_eq (A.agrees ⟨hx, A.mem⟩)]
  exact fderivWithin_eq_fderiv (uniqueDiffOn_extChartAt_target _ _ hx)
    ((A.regular.contDiffAt (A.isOpen.mem_nhds A.mem)).differentiableAt one_ne_zero)

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {g : BilinearField I M} {G G' : E → Form E} {f : E → E}

theorem FieldRep.connection (C : FieldRep I X a p Y U)
    (A : MetricRepresentative I g a p G V) (u : TangentSpace I p) :
    chartD I a p (vectorDerivativeInChart I a G X p u) =
      fderiv ℝ Y (extChartAt I a p) (chartD I a p u) +
        christoffel G (extChartAt I a p) (chartD I a p u) (Y (extChartAt I a p)) := by
  unfold vectorDerivativeInChart
  rw [C.deriv A.source, C.eval A.source C.mem]
  exact (chartD_invertible I A.source).self_apply_inverse _

/-- Two boundary chart extensions give the same geometric first derivative.
The equality is derived within the actual overlap. -/
theorem connection_overlap (R : ChartRepresentative I I id a a' p f W)
    (A : MetricRepresentative I g a p G V) (B : MetricRepresentative I g a' p G' V')
    (C : FieldRep I X a p Y U) (C' : FieldRep I X a' p Y' U') :
    vectorDerivativeInChart I a G X p = vectorDerivativeInChart I a' G' X p := by
  obtain ⟨L, hp, P⟩ := R.metric_pullback (A.restrict C.isOpen C.mem)
    (B.restrict C'.isOpen C'.mem) (mdifferentiable_id (I := I)) rfl
    (by intro z u v; rw [mfderiv_id]; rfl)
  let s := ((extChartAt I a).target ∩ L) ∩ (W ∩ U)
  have Q : MetricPullbackOn f G G' s L (V' ∩ U') :=
    ⟨P.source, P.target, P.smooth, P.unique.inter (R.isOpen.inter C.isOpen),
      fun _ h ↦ P.subset h.1, fun _ h ↦ P.mapsTo h.1, rfl, fun _ h ↦ P.metric _ h.1⟩
  have hD (z) (hz : z ∈ (extChartAt I a).source) (hw : extChartAt I a z ∈ W)
      (u : TangentSpace I z) :
      fderiv ℝ f (extChartAt I a z) (chartD I a z u) = chartD I a' z u := by
    simpa only [mfderiv_id] using! R.deriv hz hw (mdifferentiable_id z) u
  have hvec (z) (hz : z ∈ s) : fderiv ℝ f z (Y z) = Y' (f z) := by
    obtain ⟨r, hr, rfl⟩ := (extChartAt I a).surjOn hz.1.1
    have hu := (Q.mapsTo hz).2
    rw [R.agrees _ hr hz.2.1] at hu
    rw [C.eval hr hz.2.2, hD r hr hz.2.1, R.agrees _ hr hz.2.1,
      C'.eval (R.mapsTo r hr hz.2.1) hu]
    rfl
  have hY := (C.regular.contDiffAt (C.isOpen.mem_nhds C.mem)).differentiableAt one_ne_zero
  have hY' := (C'.regular.contDiffAt (C'.isOpen.mem_nhds (P.mapsTo hp).2)).differentiableAt
    one_ne_zero
  ext u
  apply (chartD_invertible I B.source).injective
  rw [← hD _ A.source R.mem, C.connection A, C'.connection B,
    Q.direction_map hvec ⟨hp, R.mem, C.mem⟩ hY hY', hD _ A.source R.mem, R.agrees _ A.source R.mem]
  rfl

/-- Divergence on a boundary model uses the same trace as in the interior. -/
def divergence (hg : SmoothMetric I g) (X : ∀ p : M, TangentSpace I p) (p : M) : ℝ :=
  LinearMap.trace ℝ _ (hg.vectorDerivative X p).toLinearMap

theorem boundary_divergence (hg : SmoothMetric I g) (hatlas : HasChartExtensions I I (id : M → M))
    (hX : IsC1Field I X) (A : MetricRepresentative I g a p G V) (C : FieldRep I X a p Y U)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) :
    divergence hg X p = (metricDensity b (G (extChartAt I a p)))⁻¹ *
      traceL (fderiv ℝ (fun y ↦ metricDensity b (G y) • Y y) (extChartAt I a p)) := by
  obtain ⟨_, hP⟩ := hg.representative_spec p
  obtain ⟨_, _, R⟩ := hatlas p p a hP.source A.source
  obtain ⟨_, _, hY⟩ := hX p p hP.source
  have he : hg.vectorDerivative X p = vectorDerivativeInChart I a G X p :=
    connection_overlap R hP A hY C
  let z := extChartAt I a p
  let D := fderiv ℝ Y z + christoffel G z (Y z)
  have hD (u : TangentSpace I p) :
      chartD I a p (hg.vectorDerivative X p u) = D (chartD I a p u) := by
    rw [he, C.connection A, A.metric.christoffel_symm A.mem]
    rfl
  obtain ⟨e, heq⟩ := chartD_invertible I A.source
  have hconj : e.toLinearEquiv.conj (hg.vectorDerivative X p).toLinearMap = D.toLinearMap := by
    apply LinearMap.ext
    intro w
    have h := hD (e.symm w)
    rw [← heq] at h
    simpa using! h
  have ht : divergence hg X p = traceL D :=
    (LinearMap.trace_conj' (hg.vectorDerivative X p).toLinearMap e.toLinearEquiv).symm.trans
      (congrArg (LinearMap.trace ℝ E) hconj)
  have hd := (C.regular.contDiffAt (C.isOpen.mem_nhds C.mem)).differentiableAt one_ne_zero
  rw [ht, ← A.metric.divergence_density A.mem b hd, mul_comm _ (metricDensity _ _)]
  exact (inv_mul_cancel_left₀ (metricDensity_pos b (A.metric.invertible _ A.mem)).ne' _).symm

end Curvature.Coarea
