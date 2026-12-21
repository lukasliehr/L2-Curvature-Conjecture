import Curvature.Connection.Setting.Level
import Curvature.Connection.Setting.Scalar

/-!
# Smooth spatial representatives

For `st:connection:setting` and `st:connection:entries`. Restricting the
metric covector to the level and raising the index there yields smooth
spatial components, also at a leaf with boundary.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

open Chart
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)
variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

namespace Level

include L in
theorem smooth_project (hg : SmoothMetric I g)
    (hh : SmoothMetric J (inducedField J I j g))
    {Y : ∀ q : M, TangentSpace I q} (hY : SmoothField I Y) :
    SmoothField J (fun q => project J j g q (Y (j q))) := by
  intro p a hp
  obtain ⟨h,U,A⟩ := hh.local_extension p a hp
  obtain ⟨G,V,B⟩ := hg.local_extension (j p) (j p) (mem_extChartAt_source _)
  obtain ⟨f,W,R⟩ := L.extension p a (j p) hp B.source
  obtain ⟨Z,D,F⟩ := hY (j p) (j p) B.source
  let S := U ∩ (W ∩ f ⁻¹' (V ∩ D))
  have ho : IsOpen S := A.metric.isOpen.inter
    (R.smooth.continuousOn.isOpen_inter_preimage R.isOpen (B.metric.isOpen.inter F.isOpen))
  have hm : extChartAt J a p ∈ S := by
    refine ⟨A.mem,R.mem,?_⟩
    rw [mem_preimage, R.agrees p hp R.mem]
    exact ⟨B.mem,F.mem⟩
  let Q (x : X) := (h x).inverse ((G (f x) (Z (f x))).comp (fderiv ℝ f x))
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
  rw [(A.metric.invertible _ hy.2.1).self_apply_inverse, ContinuousLinearMap.comp_apply,
    R.deriv hq hw (L.smooth.mdifferentiable (by simp) q), R.agrees _ hq hw, F.eval hq' hv.2,
    B.eval hq' hv.1, A.eval hq hy.2.1, project_pair hh]

end Level

namespace Setting

include L in
theorem smooth_leafE (i : Fin 3) : SmoothField J (C.leafE J j i) :=
  L.smooth_project C.metric.toSmoothMetric (C.spatial L).toSmoothMetric (C.smooth i.succ)

theorem smooth_acceleration : SmoothField I C.acceleration :=
  C.metric.smooth_vectorDerivative C.atlas (C.metric.smooth_normal C.clock C.timelike)
    (C.metric.smooth_normal C.clock C.timelike)

theorem smooth_a (i : Fin 3) : SmoothScalar I (C.a i) :=
  C.metric.smooth_pair C.smooth_acceleration (C.smooth i.succ)

theorem smooth_k (i j : Fin 3) : SmoothScalar I (C.k i j) :=
  (C.metric.smooth_pair (C.metric.smooth_vectorDerivative C.atlas (C.smooth i.succ)
    (C.metric.smooth_normal C.clock C.timelike)) (C.smooth j.succ)).neg

end Setting
end Curvature.Connection
