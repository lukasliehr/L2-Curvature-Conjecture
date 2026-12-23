import Curvature.Connection.Entries.Immersion
import Curvature.Coulomb.Window.Transport

/-!
# Restriction of the external connection to a leaf

Second assertion of `st:coulomb:transport`. A smooth tangent field on an open set of the foliation
restricts to a smooth field on each leaf. The tangential part of its ambient derivative is the
Levi-Civita derivative of the induced metric, so `𝐠(D_X F_b,F_a)` is the rotational connection
`h(∇_X F_b,F_a)` of the leaf.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coulomb.Transport

open Chart
open Cartan (VectorSmoothOn)
open Connection (Setting Level Immersion.At)
open Connection.Level (project project_pair project_tangent)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) {O : Set M}
variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

include L in
/-- The projection of a smooth field to the leaf is smooth. -/
theorem project_smooth (hg : SmoothMetric I g) (hh : SmoothMetric J (inducedField J I j g))
    {Y : ∀ q : M, TangentSpace I q} (hY : VectorSmoothOn I Y O) :
    VectorSmoothOn J (fun q => project J j g q (Y (j q))) (j ⁻¹' O) := by
  intro p hO a hp
  obtain ⟨h,U,A⟩ := hh.local_extension p a hp
  obtain ⟨G,V,B⟩ := hg.local_extension (j p) (j p) (mem_extChartAt_source _)
  obtain ⟨f,W,R⟩ := L.extension p a (j p) hp B.source
  obtain ⟨Z,D,F⟩ := hY (j p) hO (j p) B.source
  let S := U ∩ (W ∩ f ⁻¹' (V ∩ D))
  have ho : IsOpen S := A.metric.isOpen.inter
    (R.smooth.continuousOn.isOpen_inter_preimage R.isOpen (B.metric.isOpen.inter F.isOpen))
  have hm : extChartAt J a p ∈ S := by
    refine ⟨A.mem,R.mem,?_⟩
    rw [mem_preimage,R.agrees p hp R.mem]
    exact ⟨B.mem,F.mem⟩
  let Q (x : Harmonic.X) := (h x).inverse ((G (f x) (Z (f x))).comp (fderiv ℝ f x))
  have hf : ContDiffOn ℝ ∞ f S := R.smooth.mono (fun _ hx => hx.2.1)
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) S :=
    (R.smooth.fderiv_of_isOpen R.isOpen (by simp)).mono fun _ hx => hx.2.1
  have hg' := B.metric.smooth.comp hf (fun _ hx => hx.2.2.1)
  have hz' := F.smooth.comp hf (fun _ hx => hx.2.2.2)
  refine ⟨Q,S,ho,hm,(A.metric.smooth_inverse.mono inter_subset_left).clm_apply
    ((hg'.clm_apply hz').clm_comp hdf),?_⟩
  intro y hy
  obtain ⟨q,hq,rfl⟩ := (extChartAt J a).surjOn hy.1
  have hw := hy.2.2.1
  have hq' := R.mapsTo q hq hw
  have hv : f (extChartAt J a q) ∈ V ∩ D := hy.2.2.2
  rw [R.agrees _ hq hw] at hv
  rw [vectorEntry_apply hq]
  apply (A.metric.invertible _ hy.2.1).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨u,rfl⟩ := (chartD_invertible J hq).surjective w
  dsimp only [Q]
  rw [(A.metric.invertible _ hy.2.1).self_apply_inverse,ContinuousLinearMap.comp_apply,
    R.deriv hq hw (L.smooth.mdifferentiable (by simp) q),R.agrees _ hq hw,F.eval hq' hv.2,
    B.eval hq' hv.1,A.eval hq hy.2.1,project_pair hh]

include C L in
/-- A field orthogonal to T is the image of its projection to the leaf. -/
theorem project_push {q : N} {v : TangentSpace I (j q)}
    (hv : g (j q) (normal I g t (j q)) v = 0) :
    mfderiv J I j q (project J j g q v) = v := by
  apply project_tangent (C.spatial L).toSmoothMetric
  rw [L.tangent C.metric.toSmoothMetric C.clock C.timelike C.dim]
  rw [normal,map_smul,_root_.smul_apply,smul_eq_mul,C.metric.gradient_pairing] at hv
  exact (mul_eq_zero.mp hv).resolve_left (neg_ne_zero.mpr (lapse_pos (C.timelike _)).ne')

omit [IsManifold J ∞ N] in
/-- The derivative along the inclusion depends only on the germ of the field. -/
theorem along_congr (hg : SmoothMetric I g) {p : N} {Y Z : ∀ q : N, TangentSpace I (j q)}
    (he : ∀ᶠ q in 𝓝 p, Y q = Z q) (u : TangentSpace J p) :
    Hypersurface.derivativeAlong J I hg j Y p u = Hypersurface.derivativeAlong J I hg j Z p u := by
  let P (q : N) : E := chartD I (j p) (j q) (Y q)
  let Q (q : N) : E := chartD I (j p) (j q) (Z q)
  have hA : P =ᶠ[𝓝 p] Q := he.mono fun q hq => congrArg (chartD I (j p) (j q)) hq
  let D : TangentSpace J p →L[ℝ] E := mfderiv J 𝓘(ℝ,E) P p
  let D' : TangentSpace J p →L[ℝ] E := mfderiv J 𝓘(ℝ,E) Q p
  have hD : D = D' := hA.mfderiv_eq
  change (chartD I (j p) (j p)).inverse (D u + christoffel (hg.representative (j p))
    (extChartAt I (j p) (j p)) (chartD I (j p) (j p) (mfderiv J I j p u)) (P p)) = _
  rw [hD,hA.eq_of_nhds]
  rfl

/-- The tangential part of the ambient derivative is the derivative of the leaf metric. -/
theorem leaf_derivative {V : ∀ q : M, TangentSpace I q} {W : ∀ q : N, TangentSpace J q}
    (hO : IsOpen O) (hV : VectorSmoothOn I V O) (hW : VectorSmoothOn J W (j ⁻¹' O))
    (he : ∀ q, j q ∈ O → mfderiv J I j q (W q) = V (j q)) {p : N} (hp : j p ∈ O)
    (u w : TangentSpace J p) :
    inducedField J I j g p ((C.spatial L).vectorDerivative W p u) w =
      g (j p) (C.metric.vectorDerivative V (j p) (mfderiv J I j p u)) (mfderiv J I j p w) := by
  have hj := L.smooth.mdifferentiable (by simp) p
  obtain ⟨_,A⟩ := (C.spatial L).representative_spec p
  obtain ⟨_,B⟩ := C.metric.representative_spec (j p)
  obtain ⟨_,_,R⟩ := L.extension p p (j p) A.source B.source
  obtain ⟨_,_,F⟩ := C.metric.smooth_normal C.clock C.timelike (j p) (j p) B.source
  obtain ⟨_,_,G⟩ := hW p hp p A.source
  obtain ⟨_,_,S⟩ := hV (j p) hp (j p) (mem_extChartAt_source _)
  obtain ⟨_,P⟩ := L.immersion_at C R A B F
  have hd := L.defect_coords C.metric.toSmoothMetric (C.spatial L).toSmoothMetric R G u
  have e := P.tangent (chartD J p p u) (chartD J p p (W p)) (chartD J p p w)
  rw [R.agrees _ A.source R.mem,← hd,R.deriv A.source R.mem hj,B.eval B.source B.mem,map_sub,
    _root_.sub_apply] at e
  have hc : ∀ᶠ q in 𝓝 p, mfderiv J I j q (W q) = V (j q) := by
    filter_upwards [L.smooth.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hp)] with q hq
    exact he q hq
  have ha : Level.tangentDerivative J C.metric.toSmoothMetric j W p u =
      C.metric.vectorDerivative V (j p) (mfderiv J I j p u) :=
    (along_congr C.metric.toSmoothMetric hc u).trans
      (C.metric.derivativeAlong_local hj S u)
  rw [ha] at e
  rw [inducedField_apply]
  exact (sub_eq_zero.mp e).symm

/-- The restriction of the external one-form to a leaf is the rotational connection of the leaf
for the restricted frame. The restricted frame is smooth and orthonormal. -/
theorem FermiFrame.leaf {F : Fin 3 → ∀ q : M, TangentSpace I q} (h : FermiFrame C O F) :
    let W := fun (i : Fin 3) (q : N) => project J j g q (F i (j q))
    (∀ i, VectorSmoothOn J (W i) (j ⁻¹' O)) ∧
    ∀ p : N, j p ∈ O → (∀ i, mfderiv J I j p (W i p) = F i (j p)) ∧
      (∀ i k, inducedField J I j g p (W i p) (W k p) = if i = k then 1 else 0) ∧
      ∀ (u : TangentSpace J p) (a b : Fin 3), form C F (j p) (mfderiv J I j p u) a b =
        inducedField J I j g p ((C.spatial L).vectorDerivative (W b) p u) (W a p) := by
  intro W
  have hs (i) : VectorSmoothOn J (W i) (j ⁻¹' O) :=
    project_smooth L C.metric.toSmoothMetric (C.spatial L).toSmoothMetric (h.smooth i)
  have he (i) (q : N) (hq : j q ∈ O) : mfderiv J I j q (W i q) = F i (j q) :=
    project_push C L (h.adapted (j q) hq i)
  refine ⟨hs,fun p hp => ⟨fun i => he i p hp,fun i k => ?_,fun u a b => ?_⟩⟩
  · rw [inducedField_apply,he i p hp,he k p hp,h.orthonormal _ hp]
  · rw [leaf_derivative C L h.isOpen (h.smooth b) (hs b) (he b) hp,he a p hp]
    rfl

end Curvature.Coulomb.Transport
