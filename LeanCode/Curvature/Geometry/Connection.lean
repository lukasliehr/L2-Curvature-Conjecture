import Curvature.Geometry.Ambient
import Curvature.Geometry.VectorFields

/-!
# Covariant derivatives on tangent spaces in compatible charts

The direction is an arbitrary element of the ambient tangent space. In chart
coordinates we use the within-derivative on the extended chart target, including
at either face. A smooth local extension gives the same answer.
-/

open Filter Module Set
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

/-- Ambient coordinate vector of a section. -/
def vectorEntry (I : ModelWithCorners ℝ E H) (a : M) (X : ∀ p : M, TangentSpace I p)
    (y : E) : E :=
  let p := (extChartAt I a).symm y
  chartD I a p (X p)

theorem vectorEntry_apply {a p : M} (ha : p ∈ (extChartAt I a).source)
    (X : ∀ p : M, TangentSpace I p) :
    vectorEntry I a X (extChartAt I a p) = chartD I a p (X p) := by
  unfold vectorEntry
  rw [(extChartAt I a).left_inv ha]

/-- An open representative of a tangent field in the indicated chart. -/
structure VectorRepresentative (I : ModelWithCorners ℝ E H) (X : ∀ p : M, TangentSpace I p)
    (a p : M) (Y : E → E) (U : Set E) : Prop where
  isOpen : IsOpen U
  mem : extChartAt I a p ∈ U
  smooth : ContDiffOn ℝ ∞ Y U
  agrees : EqOn Y (vectorEntry I a X) ((extChartAt I a).target ∩ U)

/-- Component smoothness of a tangent field via local vector-valued extensions. -/
def SmoothField (I : ModelWithCorners ℝ E H) (X : ∀ p : M, TangentSpace I p) : Prop :=
  ∀ p a, p ∈ (extChartAt I a).source → ∃ Y U, VectorRepresentative I X a p Y U

variable {a p : M} {b : N} {U W D : Set E} {V D' : Set F} {f : E → F} {Φ : M → N}
    {X : ∀ p : M, TangentSpace I p} {Y : E → E}
    {X' : ∀ p : N, TangentSpace J p} {Y' : F → F}

theorem VectorRepresentative.eval (A : VectorRepresentative I X a p Y D) {z : M}
    (hz : z ∈ (extChartAt I a).source) (hd : extChartAt I a z ∈ D) :
    Y (extChartAt I a z) = chartD I a z (X z) :=
  (A.agrees ⟨(extChartAt I a).map_source hz, hd⟩).trans (vectorEntry_apply hz X)

theorem VectorRepresentative.deriv (A : VectorRepresentative I X a p Y D)
    (hp : p ∈ (extChartAt I a).source) :
    fderivWithin ℝ (vectorEntry I a X) (extChartAt I a).target (extChartAt I a p) =
      fderiv ℝ Y (extChartAt I a p) := by
  have he : Y =ᶠ[𝓝[(extChartAt I a).target] (extChartAt I a p)] vectorEntry I a X := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (A.isOpen.mem_nhds A.mem)]
      with y hy hD
    exact A.agrees ⟨hy, hD⟩
  have hx := (extChartAt I a).map_source hp
  rw [← he.fderivWithin_eq (A.agrees ⟨hx, A.mem⟩)]
  exact fderivWithin_eq_fderiv (uniqueDiffOn_extChartAt_target _ _ hx)
    ((A.smooth.contDiffAt (A.isOpen.mem_nhds A.mem)).differentiableAt (by simp))

/-- The derivative in an arbitrary direction, computed using a chart representative.
Its type retains the actual ambient tangent fibres. -/
def vectorDerivativeInChart (I : ModelWithCorners ℝ E H) (a : M) (G : E → Form E)
    (X : ∀ p : M, TangentSpace I p) (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p :=
  let L := chartD I a p
  let D := fderivWithin ℝ (vectorEntry I a X) (extChartAt I a).target (extChartAt I a p)
  L.inverse.comp ((D + (christoffel G (extChartAt I a p)).flip (L (X p))).comp L)

theorem VectorRepresentative.vectorDerivativeInChart_apply
    (A : VectorRepresentative I X a p Y D) (hp : p ∈ (extChartAt I a).source)
    (G : E → Form E) (u : TangentSpace I p) :
    vectorDerivativeInChart I a G X p u =
      (chartD I a p).inverse (fderiv ℝ Y (extChartAt I a p) (chartD I a p u) +
        christoffel G (extChartAt I a p) (chartD I a p u) (Y (extChartAt I a p))) := by
  unfold vectorDerivativeInChart
  rw [A.deriv hp, A.eval hp A.mem]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G : E → Form E} {G' : F → Form F}

/-- Change of chart for a vector derivative evaluated on one tangent vector.
A constant target direction can be pulled back using the inverse differential. -/
theorem Chart.MetricPullbackOn.direction_map {s : Set E} (P : MetricPullbackOn f G G' s U V)
    (he : ∀ z ∈ s, fderiv ℝ f z (Y z) = Y' (f z)) {x : E} (hx : x ∈ s)
    (hY : DifferentiableAt ℝ Y x) (hY' : DifferentiableAt ℝ Y' (f x)) (u : E) :
    fderiv ℝ f x (fderiv ℝ Y x u + christoffel G x u (Y x)) =
      fderiv ℝ Y' (f x) (fderiv ℝ f x u) +
        christoffel G' (f x) (fderiv ℝ f x u) (Y' (f x)) := by
  let A (z : E) := (fderiv ℝ f z).inverse (fderiv ℝ f x u)
  have ha (z : E) (hz : z ∈ s) : fderiv ℝ f z (A z) = fderiv ℝ f x u :=
    (P.invertible hz).self_apply_inverse _
  have H := P.vectorDeriv_map (X' := fun _ => fderiv ℝ f x u) ha he hx hY hY'
  have hu : A x = u := (P.invertible hx).inverse_apply_self _
  rw [vectorDeriv, vectorDeriv, hu] at H
  exact H

variable [IsManifold I 1 M] [IsManifold J 1 N]
    {g : BilinearField I M} {h : BilinearField J N}

omit [IsManifold I 1 M] in
theorem MetricRepresentative.restrict (A : MetricRepresentative I g a p G U)
    (hD : IsOpen D) (hpD : extChartAt I a p ∈ D) :
    MetricRepresentative I g a p G (U ∩ D) :=
  ⟨A.source, ⟨A.mem, hpD⟩, A.metric.mono (A.metric.isOpen.inter hD) inter_subset_left,
    fun _ hy => A.agrees ⟨hy.1, hy.2.1⟩⟩

theorem ChartRepresentative.vectorDerivative_map (R : ChartRepresentative I J Φ a b p f W)
    (A : MetricRepresentative I g a p G U) (B : MetricRepresentative J h b (Φ p) G' V)
    (hΦ : MDifferentiable I J Φ) (hdim : finrank ℝ E = finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v))
    (C : VectorRepresentative I X a p Y D) (C' : VectorRepresentative J X' b (Φ p) Y' D')
    (he : ∀ z, mfderiv I J Φ z (X z) = X' (Φ z)) (u : TangentSpace I p) :
    mfderiv I J Φ p (vectorDerivativeInChart I a G X p u) =
      vectorDerivativeInChart J b G' X' (Φ p) (mfderiv I J Φ p u) := by
  obtain ⟨L, hp, P⟩ := R.metric_pullback (A.restrict C.isOpen C.mem)
    (B.restrict C'.isOpen C'.mem) hΦ hdim hiso
  let s := ((extChartAt I a).target ∩ L) ∩ (W ∩ D)
  have P' : MetricPullbackOn f G G' s L (V ∩ D') :=
    ⟨P.source, P.target, P.smooth, P.unique.inter (R.isOpen.inter C.isOpen),
      fun _ hy => P.subset hy.1, fun _ hy => P.mapsTo hy.1, P.dim, fun _ hy => P.metric _ hy.1⟩
  have hz : ∀ z ∈ s, fderiv ℝ f z (Y z) = Y' (f z) := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := (extChartAt I a).surjOn hz.1.1
    have hu : extChartAt I a r ∈ W := hz.2.1
    have hy : extChartAt I a r ∈ D := hz.2.2
    have hy' := (P'.mapsTo hz).2
    rw [R.agrees _ hr hu] at hy'
    rw [C.eval hr hy, R.deriv hr hu (hΦ r), R.agrees _ hr hu, C'.eval (R.mapsTo r hr hu) hy', he]
  have hY := (C.smooth.contDiffAt (C.isOpen.mem_nhds C.mem)).differentiableAt (by simp)
  have hY' : DifferentiableAt ℝ Y' (f (extChartAt I a p)) :=
    (C'.smooth.contDiffAt (C'.isOpen.mem_nhds (P.mapsTo hp).2)).differentiableAt (by simp)
  have H := P'.direction_map hz ⟨hp, R.mem, C.mem⟩ hY hY' (chartD I a p u)
  rw [R.deriv A.source R.mem (hΦ p), R.agrees p A.source R.mem] at H
  apply (chartD_invertible J B.source).injective
  rw [← R.deriv A.source R.mem (hΦ p), C.vectorDerivativeInChart_apply A.source,
    C'.vectorDerivativeInChart_apply B.source, (chartD_invertible I A.source).self_apply_inverse,
    (chartD_invertible J B.source).self_apply_inverse, H]

namespace SmoothMetric

/-- The Levi-Civita derivative on tangent spaces, linear in the direction.
The input field is used only through its germ at the indicated point. -/
def vectorDerivative (hg : SmoothMetric I g) (X : ∀ p : M, TangentSpace I p) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  vectorDerivativeInChart I p (hg.representative p) X p

theorem vectorDerivative_map (hg : SmoothMetric I g) (hh : SmoothMetric J h)
    (hΦ : MDifferentiable I J Φ) (he : HasChartExtensions I J Φ)
    (hdim : finrank ℝ E = finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v))
    (hX : SmoothField I X) (hX' : SmoothField J X')
    (hmap : ∀ z, mfderiv I J Φ z (X z) = X' (Φ z)) (p : M) (u : TangentSpace I p) :
    mfderiv I J Φ p (hg.vectorDerivative X p u) =
      hh.vectorDerivative X' (Φ p) (mfderiv I J Φ p u) := by
  obtain ⟨_, hG⟩ := hg.representative_spec p
  obtain ⟨_, hH⟩ := hh.representative_spec (Φ p)
  obtain ⟨_, _, hF⟩ := he p p (Φ p) hG.source hH.source
  obtain ⟨_, _, hY⟩ := hX p p hG.source
  obtain ⟨_, _, hY'⟩ := hX' (Φ p) (Φ p) hH.source
  exact hF.vectorDerivative_map hG hH hΦ hdim hiso hY hY' hmap u

theorem vectorDerivative_eq (hg : SmoothMetric I g)
    (hatlas : HasChartExtensions I I (id : M → M)) (hX : SmoothField I X)
    (A : MetricRepresentative I g a p G U) :
    hg.vectorDerivative X p = vectorDerivativeInChart I a G X p := by
  obtain ⟨_, hP⟩ := hg.representative_spec p
  obtain ⟨_, _, R⟩ := hatlas p p a hP.source A.source
  obtain ⟨_, _, C⟩ := hX p p hP.source
  obtain ⟨_, _, C'⟩ := hX p a A.source
  ext u
  simpa only [mfderiv_id] using! R.vectorDerivative_map hP A (mdifferentiable_id (I := I)) rfl
    (by intro z v w; rw [mfderiv_id]; rfl) C C' (by intro z; rw [mfderiv_id]; rfl) u

/-- Compute the geometric derivative in any compatible extended chart. -/
theorem vectorDerivative_eval (hg : SmoothMetric I g)
    (hatlas : HasChartExtensions I I (id : M → M)) (hX : SmoothField I X)
    (A : MetricRepresentative I g a p G U) (C : VectorRepresentative I X a p Y D)
    (u : TangentSpace I p) :
    chartD I a p (hg.vectorDerivative X p u) =
      fderiv ℝ Y (extChartAt I a p) (chartD I a p u) +
        christoffel G (extChartAt I a p) (chartD I a p u) (Y (extChartAt I a p)) := by
  rw [hg.vectorDerivative_eq hatlas hX A, C.vectorDerivativeInChart_apply A.source,
    (chartD_invertible I A.source).self_apply_inverse]

theorem smooth_vectorDerivative (hg : SmoothMetric I g)
    (hatlas : HasChartExtensions I I (id : M → M))
    {Z : ∀ p : M, TangentSpace I p} (hZ : SmoothField I Z) (hX : SmoothField I X) :
    SmoothField I (fun p => hg.vectorDerivative X p (Z p)) := by
  letI := FiniteDimensional.complete ℝ E
  intro p a ha
  obtain ⟨G, U, A⟩ := hg.local_extension p a ha
  obtain ⟨Y, D, C⟩ := hX p a ha
  obtain ⟨Y', D', C'⟩ := hZ p a ha
  let L := U ∩ (D ∩ D')
  have ho : IsOpen L := A.metric.isOpen.inter (C.isOpen.inter C'.isOpen)
  refine ⟨vectorDeriv (christoffel G) Y' Y, L, ho, ⟨A.mem, C.mem, C'.mem⟩,
    contDiffOn_vectorDeriv ho (A.metric.smooth_christoffel.mono inter_subset_left)
      (C'.smooth.mono (fun _ hx => hx.2.2)) (C.smooth.mono (fun _ hx => hx.2.1)), ?_⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (extChartAt I a).surjOn hy.1
  have B : MetricRepresentative I g a z G U := ⟨hz, hy.2.1, A.metric, A.agrees⟩
  have R : VectorRepresentative I X a z Y D := ⟨C.isOpen, hy.2.2.1, C.smooth, C.agrees⟩
  rw [vectorEntry_apply hz, hg.vectorDerivative_eval hatlas hX B R, vectorDeriv,
    C'.eval hz hy.2.2.2]

end SmoothMetric

end Curvature
