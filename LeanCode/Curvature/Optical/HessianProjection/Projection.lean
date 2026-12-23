import Curvature.Optical.AngularGeometry.SubmanifoldConnection

/-!
# The projected connection of a submanifold with nondegenerate induced metric

Lemma `st:fm143-1:hessian-projection`, second part. The ambient metric is smooth and nondegenerate
of any signature, and so is the induced metric. The orthogonal projection of the ambient Levi-Civita
derivative of a tangent field is the derivative for the induced metric. Both manifolds may have
boundary faces. In charts the identity of the lowered Christoffel symbols holds at the interior
points. Both sides are continuous for the local smooth extensions of the metrics and of the
inclusion, so the identity also holds on a face of the submanifold.
-/

open Filter Function Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.HessianProjection

open AngularGeometry AngularGeometry.Along Chart InducedConnection

variable {E F H K P N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
  [TopologicalSpace N] [ChartedSpace H P] [ChartedSpace K N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [IsManifold I ∞ P] [IsManifold J ∞ N] {h : BilinearField J N} {j : P → N} {p : P}
  (hg : SmoothMetric I (inducedField I J j h)) (hh : SmoothMetric J h) (hj : ContMDiff I J ∞ j)

section Chart
variable {f : E → F} {W U : Set E} {V : Set F} {G : E → Form E} {G' : F → Form F}
  (R : ChartRepresentative I J j p (j p) p f W)
  (A : MetricRepresentative I (inducedField I J j h) p p G U)
  (B : MetricRepresentative J h (j p) (j p) G' V)
include R A B hj

/-- In charts the metric of the submanifold is the pullback by the extended inclusion on the chart
image, which is the closure of its interior near p. -/
theorem chart_metric {y : E} (hy : y ∈ (extChartAt I p).target) (hU : y ∈ U) (hW : y ∈ W)
    (hV : f y ∈ V) (u v : E) : G y u v = G' (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) := by
  obtain ⟨z,hz,rfl⟩ := (extChartAt I p).surjOn hy
  obtain ⟨u,rfl⟩ := (chartD_invertible I hz).surjective u
  obtain ⟨v,rfl⟩ := (chartD_invertible I hz).surjective v
  have hjz := (hj z).mdifferentiableAt (by simp)
  rw [R.agrees _ hz hW] at hV ⊢
  rw [A.eval hz hU,R.deriv hz hW hjz,R.deriv hz hW hjz,B.eval (R.mapsTo _ hz hW) hV,
    inducedField_apply]

/-- `ḡ(Γ̄(u,v),w) = g(D²f(u,v)+Γ(df u,df v),df w)` at the chart image of p. -/
theorem christoffel_face (u v w : E) :
    G (extChartAt I p p) (christoffel G (extChartAt I p p) u v) w =
      G' (f (extChartAt I p p)) (fderiv ℝ (fderiv ℝ f) (extChartAt I p p) u v +
        christoffel G' (f (extChartAt I p p)) (fderiv ℝ f (extChartAt I p p) u)
          (fderiv ℝ f (extChartAt I p p) v)) (fderiv ℝ f (extChartAt I p p) w) := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ F
  set x := extChartAt I p p
  have hfV : f x ∈ V := by rw [R.agrees _ A.source R.mem]; exact B.mem
  let O := U ∩ (W ∩ f ⁻¹' V)
  have hO : IsOpen O := A.metric.isOpen.inter
    (R.smooth.continuousOn.isOpen_inter_preimage R.isOpen B.metric.isOpen)
  have hx : x ∈ O := ⟨A.mem,R.mem,hfV⟩
  let O' := interior (extChartAt I p).target ∩ O
  have hO' : IsOpen O' := isOpen_interior.inter hO
  have C : InChart f G G' O' V := ⟨A.metric.mono hO' fun _ hy => hy.2.1,B.metric,
    R.smooth.mono fun _ hy => hy.2.2.1,fun _ hy => hy.2.2.2,fun y hy u v =>
      chart_metric hj R A B (interior_subset hy.1) hy.2.1 hy.2.2.1 hy.2.2.2 u v⟩
  have hf : ContDiffAt ℝ ∞ f x := R.smooth.contDiffAt (R.isOpen.mem_nhds R.mem)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hdd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) x := hd.fderiv_right (by simp)
  have hG := (A.metric.smooth.contDiffAt (A.metric.isOpen.mem_nhds A.mem)).continuousAt
  have hΓ := (A.metric.smooth_christoffel.contDiffAt
    (A.metric.isOpen.mem_nhds A.mem)).continuousAt
  have hn := B.metric.isOpen.mem_nhds hfV
  have hG' := (B.metric.smooth.contDiffAt hn).continuousAt.comp hf.continuousAt
  have hΓ' := (B.metric.smooth_christoffel.contDiffAt hn).continuousAt.comp hf.continuousAt
  have hc (z : E) : ContinuousAt (fun y => fderiv ℝ f y z) x := hd.continuousAt.clm_apply
    continuousAt_const
  have hl : ContinuousAt (fun y => G y (christoffel G y u v) w) x :=
    (hG.clm_apply ((hΓ.clm_apply continuousAt_const).clm_apply continuousAt_const)).clm_apply
      continuousAt_const
  have hr : ContinuousAt (fun y => G' (f y) (fderiv ℝ (fderiv ℝ f) y u v +
      christoffel G' (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)) (fderiv ℝ f y w)) x :=
    (hG'.clm_apply (((hdd.continuousAt.clm_apply continuousAt_const).clm_apply
      continuousAt_const).add ((hΓ'.clm_apply (hc u)).clm_apply (hc v)))).clm_apply (hc w)
  refine tendsto_nhds_unique_of_frequently_eq hl hr ?_
  have hm : x ∈ closure (interior (extChartAt I p).target) :=
    extChartAt_target_subset_closure_interior (mem_extChartAt_target p)
  refine ((mem_closure_iff_frequently.mp hm).and_eventually (hO.mem_nhds hx)).mono ?_
  exact fun y hy => C.christoffel_pair ⟨hy.1,hy.2⟩ u v w

end Chart

section Submanifold
variable (he : HasChartExtensions I J j)
include hj he

/-- The projection of the restricted ambient connection is the induced connection. The source may
have a boundary, where smoothness of the inclusion means local smooth extension in charts. -/
theorem projected_derivative {Y : ∀ q : P, TangentSpace I q}
    (hY : MDifferentiableAt I I.tangent (T% Y) p) (u : TangentSpace I p) :
    Smooth I J j p (fun q => mfderiv I J j q (Y q)) ∧
      projection hg p (derivative I hh (fun q => mfderiv I J j q (Y q)) p u) =
        hg.vectorDerivative Y p u := by
  obtain ⟨U,A⟩ := hg.representative_spec p
  obtain ⟨V,B⟩ := hh.representative_spec (j p)
  obtain ⟨f,W,R⟩ := he p p (j p) A.source B.source
  have ha := mem_extChartAt_source (I := I) p
  have hx := mem_extChartAt_target (I := I) p
  have hd := (hj p).mdifferentiableAt (by simp)
  have hY' : MDifferentiableAt I 𝓘(ℝ,E) (entry I (id : P → P) p Y) p :=
    (smooth_iff mdifferentiableAt_id Y).mp hY
  have hc : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I p) p :=
    mdifferentiableAt_extChartAt (mem_chart_source H p)
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) (extChartAt I p p) :=
    (R.smooth.contDiffAt (R.isOpen.mem_nhds R.mem)).fderiv_right (by simp)
  have hφ : HasFDerivAt (fun x : E × E => fderiv ℝ f x.1 x.2) _
      (extChartAt I p p,entry I (id : P → P) p Y p) :=
    ((hdf.differentiableAt (by simp)).hasFDerivAt.comp
      (extChartAt I p p,entry I (id : P → P) p Y p) hasFDerivAt_fst).clm_apply hasFDerivAt_snd
  have hm := mvfderiv_comp₂ hc hY' hφ
  have hq : entry J j p (fun q => mfderiv I J j q (Y q)) =ᶠ[𝓝 p]
    fun q => fderiv ℝ f (extChartAt I p q) (entry I (id : P → P) p Y q) := push_entry R hj Y
  have hs : MDifferentiableAt I 𝓘(ℝ,F) (entry J j p fun q => mfderiv I J j q (Y q)) p :=
    hm.1.congr_of_eventuallyEq hq
  refine ⟨(smooth_iff hd _).mpr hs,?_⟩
  apply (chartD_invertible I ha).injective
  rw [projection_entry R hg hh hj,derivative_chart,Current.tangent_derivative_apply]
  have hv : mvfderiv I (entry J j p fun q => mfderiv I J j q (Y q)) p u =
      fderiv ℝ f (extChartAt I p p) (mvfderiv I (entry I (id : P → P) p Y) p u) +
        fderiv ℝ (fderiv ℝ f) (extChartAt I p p) (chartD I p p u) (chartD I p p (Y p)) :=
    (DFunLike.congr_fun hq.mfderiv_eq u).trans (hm.2 u)
  have hw : mvfderiv I (entry I (id : P → P) p Y) p u =
      fderivWithin ℝ (vectorEntry I p Y) (extChartAt I p).target (extChartAt I p p)
        (chartD I p p u) := (vector_entry_deriv hY' u).symm
  have hp : f (extChartAt I p p) = extChartAt J (j p) (j p) := R.agrees p ha R.mem
  apply (A.metric.invertible _ A.mem).injective
  refine ContinuousLinearMap.ext fun w => ?_
  rw [project_pair (A.metric.invertible _ A.mem),hv,hw,← R.deriv ha R.mem hd,
    ← R.deriv ha R.mem hd,← hp]
  have h₁ := chart_metric hj R A B hx A.mem R.mem (by rw [hp]; exact B.mem)
  have h₂ := christoffel_face hj R A B (chartD I p p u) (chartD I p p (Y p)) w
  simp only [map_add,add_apply] at h₂ ⊢
  rw [h₁,h₂,add_assoc]

/-- The same identity for every ambient field that extends the tangent field near p. -/
theorem projected_extension {Y : ∀ q : P, TangentSpace I q} {Z : ∀ q : N, TangentSpace J q}
    (hY : MDifferentiableAt I I.tangent (T% Y) p)
    (hZ : MDifferentiableAt J J.tangent (T% Z) (j p))
    (hYZ : ∀ᶠ q in 𝓝 p, Z (j q) = mfderiv I J j q (Y q)) (u : TangentSpace I p) :
    projection hg p (hh.vectorDerivative Z (j p) (mfderiv I J j p u)) =
      hg.vectorDerivative Y p u := by
  have hd := (hj p).mdifferentiableAt (by simp)
  obtain ⟨h₁,h₂⟩ := projected_derivative hg hh hj he hY u
  have h₃ := (rule hh hd u).congr ⟨h₁,rfl⟩ hYZ
  rw [← h₂,← (derivative_ambient hh hd hZ u).2,h₃.2]

/-- **Lemma** `st:fm143-1:hessian-projection`, second part. If the induced metric is nondegenerate,
it is a smooth metric and has an orthogonal projection to the tangent spaces, which is unique. The
projection of the ambient Levi-Civita derivative of a tangent field, taken along the submanifold or
for any ambient extension, is the Levi-Civita derivative of the induced metric. -/
theorem induced_connection (hn : ∀ q, Injective (inducedField I J j h q)) :
    ∃ hg : SmoothMetric I (inducedField I J j h),
      (∀ (p : P) (z : TangentSpace J (j p)) (v' : TangentSpace I p),
        (∀ v, h (j p) (z - mfderiv I J j p v') (mfderiv I J j p v) = 0) ↔
          v' = projection hg p z) ∧
      ∀ (p : P) (u : TangentSpace I p) (Y : ∀ q : P, TangentSpace I q),
        MDifferentiableAt I I.tangent (T% Y) p →
          projection hg p (derivative I hh (fun q => mfderiv I J j q (Y q)) p u) =
              hg.vectorDerivative Y p u ∧
            ∀ Z : ∀ q : N, TangentSpace J q, MDifferentiableAt J J.tangent (T% Z) (j p) →
              (∀ᶠ q in 𝓝 p, Z (j q) = mfderiv I J j q (Y q)) →
                projection hg p (hh.vectorDerivative Z (j p) (mfderiv I J j p u)) =
                  hg.vectorDerivative Y p u := by
  have hg := smooth_inducedField hh (hj.mdifferentiable (by simp)) he hn
  refine ⟨hg,fun p z v' => ⟨fun hv => ?_,?_⟩,fun p u Y hY =>
    ⟨(projected_derivative hg hh hj he hY u).2,fun Z hZ hYZ =>
      projected_extension hg hh hj he hY hZ hYZ u⟩⟩
  · refine hg.nondegenerate p (ContinuousLinearMap.ext fun v => ?_)
    have h₁ := hv v
    rw [map_sub,sub_apply,sub_eq_zero] at h₁
    exact h₁.symm.trans (projection_pair hg p z v).symm
  · rintro rfl
    exact projection_normal hg p z

end Submanifold

end Curvature.Optical.HessianProjection
