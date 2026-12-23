import Curvature.Atoms.Setting.Fields
import Curvature.Geometry.TimeCut.Composition
import Curvature.Geometry.TimeCut.Transport
import Curvature.Optical.ShortNull.Ambient

/-!
# Restriction of an adapted frame along a local isometry

For `st:fd156-1:product` and `st:fd156-1:faces`. The inclusion of a time strip in a larger
product is smooth with local extensions and has invertible differential, also at the new caps.
The metric, the clock and the adapted frame pull back along every such map. The connection
matrices, the frame derivatives, the wave operator, the second form, the vacuum equation and the
Coulomb condition of the pullback are the original ones at the image points.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ProductSlab

open Connection (D Mat sign lower matrix rot hessian HasLevels)

variable {E H M F K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {Φ : N → M}

/-- A smooth map with local extensions and invertible differential at every point, the caps
included. -/
structure Etale (J : ModelWithCorners ℝ F K) (I : ModelWithCorners ℝ E H) (Φ : N → M) :
    Prop where
  dim : finrank ℝ F = finrank ℝ E
  smooth : ContMDiff J I ∞ Φ
  extensions : HasChartExtensions J I Φ
  invertible : ∀ p, (mfderiv J I Φ p).IsInvertible

namespace Etale

variable (h : Etale J I Φ)

include h in
theorem mdiff : MDifferentiable J I Φ := h.smooth.mdifferentiable (by simp)

/-- The differential as an isomorphism of tangent spaces. -/
def push (p : N) : TangentSpace J p ≃L[ℝ] TangentSpace I (Φ p) := (h.invertible p).choose

theorem push_apply (p : N) (v : TangentSpace J p) : h.push p v = mfderiv J I Φ p v :=
  DFunLike.congr_fun (h.invertible p).choose_spec v

theorem push_symm (p : N) (w : TangentSpace I (Φ p)) :
    mfderiv J I Φ p ((h.push p).symm w) = w := by
  rw [← h.push_apply,ContinuousLinearEquiv.apply_symm_apply]

include h in
/-- The chain rule along the map. -/
theorem deriv {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (p : N) (v : TangentSpace J p) :
    mvfderiv J (f ∘ Φ) p v = mvfderiv I f (Φ p) (mfderiv J I Φ p v) :=
  mfderiv_comp_apply p (hf (Φ p)) (h.mdiff p) v

include h in
theorem scalar {f : M → ℝ} (hf : SmoothScalar I f) : SmoothScalar J (f ∘ Φ) :=
  hf.comp h.extensions

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] in
include h in
/-- A field whose image is a smooth field is smooth. -/
theorem field {Y : ∀ p : M, TangentSpace I p} (hY : SmoothField I Y)
    {Z : ∀ p : N, TangentSpace J p} (hZ : ∀ p, mfderiv J I Φ p (Z p) = Y (Φ p)) :
    SmoothField J Z := by
  letI := FiniteDimensional.complete ℝ F
  intro p q hp
  have hm := mem_extChartAt_source (I := I) (Φ p)
  obtain ⟨f,U,R⟩ := h.extensions p q (Φ p) hp hm
  obtain ⟨y,V,Y'⟩ := hY _ _ hm
  have hd : (fderiv ℝ f (extChartAt J q p)).IsInvertible := by
    obtain ⟨c,hc⟩ := chartD_invertible J hp
    obtain ⟨c',hc'⟩ := chartD_invertible I hm
    refine ⟨(c.symm.trans (h.push p)).trans c',ContinuousLinearMap.ext fun u => ?_⟩
    obtain ⟨v,rfl⟩ := c.surjective u
    change c' (h.push p (c.symm (c v))) = _
    rw [c.symm_apply_apply,h.push_apply,show c v = chartD J q p v from DFunLike.congr_fun hc v,
      R.deriv hp R.mem (h.mdiff p)]
    exact DFunLike.congr_fun hc' _
  let B := {L : F →L[ℝ] E | L.IsInvertible}
  have hb : IsOpen B := ContinuousLinearEquiv.isOpen
  have hi : ContDiffOn ℝ ∞ ContinuousLinearMap.inverse B :=
    hb.contDiffOn_iff.mpr fun _ h => ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse h
  have df := R.smooth.fderiv_of_isOpen R.isOpen (m := ∞) (by simp)
  let W := (U ∩ f ⁻¹' V) ∩ (fderiv ℝ f) ⁻¹' B
  have ho : IsOpen W := (df.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (R.smooth.continuousOn.isOpen_inter_preimage R.isOpen Y'.isOpen) hb
  have hw : extChartAt J q p ∈ W := by
    refine ⟨⟨R.mem,?_⟩,hd⟩
    rw [mem_preimage,R.agrees p hp R.mem]
    exact Y'.mem
  refine ⟨fun z => (fderiv ℝ f z).inverse (y (f z)),W,ho,hw,
    (hi.comp (df.mono fun _ hz => hz.1.1) inter_subset_right).clm_apply
      (Y'.smooth.comp (R.smooth.mono fun _ hz => hz.1.1) fun _ hz => hz.1.2),?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := (extChartAt J q).surjOn hz.1
  have hv : f (extChartAt J q w) ∈ V := hz.2.1.2
  rw [R.agrees w hw hz.2.1.1] at hv
  have hD : (fderiv ℝ f (extChartAt J q w)).IsInvertible := hz.2.2
  apply hD.injective
  rw [hD.self_apply_inverse,vectorEntry_apply hw,R.deriv hw hz.2.1.1 (h.mdiff _),hZ,
    R.agrees _ hw hz.2.1.1,Y'.eval (R.mapsTo _ hw hz.2.1.1) hv]

variable {g : BilinearField I M} {t f : M → ℝ}

include h in
theorem metric (hg : SmoothMetric I g) : SmoothMetric J (inducedField J I Φ g) := by
  refine smooth_inducedField hg h.mdiff h.extensions fun p v w he => ?_
  apply (h.invertible p).injective
  apply hg.nondegenerate
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨u,rfl⟩ := (h.invertible p).surjective z
  exact DFunLike.congr_fun he u

include h in
theorem lorentzian (hg : IsLorentzian I g) : IsLorentzian J (inducedField J I Φ g) := by
  refine ⟨h.metric hg.toSmoothMetric,h.dim.symm ▸ hg.dim,fun p => ?_⟩
  obtain ⟨b,hb⟩ := hg.frame (Φ p)
  refine ⟨(b.map (h.push p).symm.toLinearEquiv).reindex (finCongr h.dim.symm),fun i j => ?_⟩
  have he (k : Fin (finrank ℝ F)) : mfderiv J I Φ p
      ((b.map (h.push p).symm.toLinearEquiv).reindex (finCongr h.dim.symm) k) =
        b (Fin.cast h.dim k) := by
    rw [Basis.reindex_apply,Basis.map_apply]
    exact h.push_symm p _
  rw [ContinuousLinearMap.toBilinForm_apply,inducedField_apply,he,he]
  refine (hb _ _).trans ?_
  simp only [Fin.ext_iff,Fin.val_cast]

include h in
/-- The Levi-Civita derivative restricts. -/
theorem derivative (hg : SmoothMetric I g) {Y : ∀ p : M, TangentSpace I p}
    {Z : ∀ p : N, TangentSpace J p} (hY : SmoothField I Y)
    (hZ : ∀ p, mfderiv J I Φ p (Z p) = Y (Φ p)) (p : N) (v : TangentSpace J p) :
    mfderiv J I Φ p ((h.metric hg).vectorDerivative Z p v) =
      hg.vectorDerivative Y (Φ p) (mfderiv J I Φ p v) :=
  (h.metric hg).vectorDerivative_map hg h.mdiff h.extensions h.dim (fun _ _ _ => rfl)
    (h.field hY hZ) hY hZ p v

include h in
theorem gradient (hg : SmoothMetric I g) (hf : SmoothScalar I f) (p : N) :
    mfderiv J I Φ p (Curvature.gradient J (inducedField J I Φ g) (f ∘ Φ) p) =
      Curvature.gradient I g f (Φ p) :=
  (h.metric hg).gradient_map hg h.mdiff h.extensions h.dim (fun _ _ _ => rfl) hf (fun _ => rfl) p

include h in
theorem clockSquare (hg : SmoothMetric I g) (ht : SmoothScalar I t) (p : N) :
    Curvature.clockSquare J (inducedField J I Φ g) (t ∘ Φ) p =
      Curvature.clockSquare I g t (Φ p) :=
  (h.metric hg).clockSquare_map hg h.mdiff h.extensions h.dim (fun _ _ _ => rfl) ht
    (fun _ => rfl) p

include h in
theorem lapse (hg : SmoothMetric I g) (ht : SmoothScalar I t) (p : N) :
    Curvature.lapse J (inducedField J I Φ g) (t ∘ Φ) p = Curvature.lapse I g t (Φ p) :=
  (h.metric hg).lapse_map hg h.mdiff h.extensions h.dim (fun _ _ _ => rfl) ht (fun _ => rfl) p

include h in
theorem normal (hg : SmoothMetric I g) (ht : SmoothScalar I t) (p : N) :
    mfderiv J I Φ p (Curvature.normal J (inducedField J I Φ g) (t ∘ Φ) p) =
      Curvature.normal I g t (Φ p) :=
  (h.metric hg).normal_map hg h.mdiff h.extensions h.dim (fun _ _ _ => rfl) ht (fun _ => rfl) p

include h in
theorem hessian (hg : SmoothMetric I g) (hf : SmoothScalar I f) (p : N)
    (u v : TangentSpace J p) : Connection.hessian (h.metric hg) (f ∘ Φ) p u v =
      Connection.hessian hg f (Φ p) (mfderiv J I Φ p u) (mfderiv J I Φ p v) :=
  congrArg (fun w => g (Φ p) w (mfderiv J I Φ p v)) (h.derivative hg
    (Coarea.smooth_gradient hg hf) (h.gradient hg hf) p u)

include h in
theorem ambient (ha : HasChartExtensions J J (id : N → N)) (A : Optical.ShortNull.Ambient I g t) :
    Optical.ShortNull.Ambient J (inducedField J I Φ g) (t ∘ Φ) where
  dim := h.dim.trans A.dim
  atlas := ha
  metric := h.lorentzian A.metric
  clock := h.scalar A.clock
  timelike p := (h.clockSquare A.metric.toSmoothMetric A.clock p).trans_lt (A.timelike _)

end Etale
end Curvature.ProductSlab
