import Curvature.Optical.Negative.Incoming
import Curvature.Optical.Negative.ScreenFrame.Embedding
import Curvature.Optical.CutSlots

/-!
# Gaussian curvature of the signed section

For `st:first-optical:fixed-ordinary:rows` on an open product,
apply the two existing Gauss equations in succession. The spatial
level normal points toward increasing u = −U, so its second form
is (χ̲ − χ)/2. The time-normal form is −(χ + χ̲)/2.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation
open CutLevel (Plane)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)
local notation "P" => 𝓘(ℝ,Plane)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

private theorem match_curvature {h k : BilinearField S M} (H : SmoothMetric S h)
    (K : SmoothMetric S k) (he : h = k) {p : M} (x y : TangentSpace S p) :
    H.four p x y x y = K.four p x y x y := by
  subst k
  rfl

private theorem slice_gauss (a : Data (E := E) I M) {t : I} {p : M} (x y : TangentSpace S p) :
    a.smooth.four (t,p) (0,x) (0,y) (0,x) (0,y) =
      (a.riemannian t t.property).four p x y x y +
        (a.second t p x x * a.second t p y y - a.second t p x y * a.second t p y x) := by
  have H := (a.embedded t).gauss p x y x y
  rw [leaf_deriv, leaf_deriv, ← a.second_eq, match_curvature _ _ (a.leaf_metric t),
    neg_one_mul, sub_neg_eq_add] at H
  exact H

variable (f : Negative a O) (t : I) {c : ℝ} (q : (f.cutLevel t).level c)

private theorem level_form (x y : (f.cutLevel t).tangent q) :
    letI := ((f.cutLevel t).embedded c).charted
    letI := ((f.cutLevel t).embedded c).manifold
    letI := tangent_finite A (t,q.val)
    let L := f.cutLift t q
    ((f.cutLevel t).spatial_embedding c).form q x y =
      (bilinear (f.chiBar (t,q.val)) (L.e x) (L.e y) -
        bilinear (f.chi (t,q.val)) (L.e x) (L.e y)) / 2 := by
  letI := ((f.cutLevel t).embedded c).charted
  letI := ((f.cutLevel t).embedded c).manifold
  letI := tangent_finite A (t,q.val)
  intro L
  have hp : (t,q.val) ∈ O := q.property.1
  have hh : ((f.cutLevel t).spatial_embedding c).form q x y =
      f.phase.increasingTheta (t,q.val) (L.e x) (L.e y) := by
    let C := f.cutLevel t
    let N := Initial.LocalLevels.normal C.h C.u
    have H := C.spatial_embedding c
    have hd := (C.levelData.smooth_normal.contMDiffAt
      (C.isOpen.mem_nhds q.property.1)).mdifferentiableAt (by simp)
    rw [H.riemannian_form, Hypersurface.derivativeAlong_extension (Z := N)
      H.ambient (H.embedding.contMDiff.mdifferentiable (by simp) q) hd
      (Eventually.of_forall fun _ => rfl), Phase.increasingTheta]
    dsimp only [L]
    rw [f.cutLift_apply, f.cutLift_apply]
    rfl
  rw [hh, f.chiBar_eq hp, f.kP_apply]
  linarith only [f.phase.chi_increasing hp (L.e x) (L.e y)]

private theorem slice_form (x y : (f.cutLevel t).tangent q) :
    letI := tangent_finite A (t,q.val)
    let L := f.cutLift t q
    a.second t q.val ((f.cutLevel t).inclusion q x) ((f.cutLevel t).inclusion q y) =
      -(bilinear (f.chi (t,q.val)) (L.e x) (L.e y) +
        bilinear (f.chiBar (t,q.val)) (L.e x) (L.e y)) / 2 := by
  letI := tangent_finite A (t,q.val)
  intro L
  have hp : (t,q.val) ∈ O := q.property.1
  have hk : bilinear (f.kP (t,q.val)) (L.e x) (L.e y) =
      a.second t q.val ((f.cutLevel t).inclusion q x) ((f.cutLevel t).inclusion q y) := by
    rw [f.kP_apply]
    dsimp only [L]
    rw [f.cutLift_apply, f.cutLift_apply]
  rw [f.chiBar_eq hp, hk]
  ring

private theorem det_pair (u v : Fin 2 → Fin 2 → ℝ)
    (hu : u 1 0 = u 0 1) (hv : v 1 0 = v 0 1) :
    let k (i j) := -(u i j + v i j) / 2
    let d (i j) := (v i j - u i j) / 2
    k 0 0 * k 1 1 - k 0 1 * k 1 0 - (d 0 0 * d 1 1 - d 0 1 * d 1 0) =
      ((∑ i, u i i) * (∑ i, v i i) - ∑ i, ∑ j, u i j * v i j) / 2 := by
  simp only [Fin.sum_univ_two, hu, hv]
  ring

namespace Cut

variable {f t} (K : f.Cut t c) {e : Basis (Fin 2) ℝ ((f.cutLevel t).tangent q)}

theorem gauss_open (he : K.PositiveFrame q e) :
    -f.rho (t,q.val) = (f.cutLevel t).K q e +
      (f.tau (t,q.val) * f.tauBar (t,q.val) - f.screen.pair f.chi f.chiBar (t,q.val)) / 2 := by
  letI := ((f.cutLevel t).embedded c).charted
  letI := ((f.cutLevel t).embedded c).manifold
  letI := tangent_finite A (t,q.val)
  let L := f.cutLift t q
  let C := f.cutLevel t
  let X := fun i => C.inclusion q (e i)
  let Y := e.map L.e
  have hp : (t,q.val) ∈ O := q.property.1
  have hy : Observer.OrthoFrame (f.screen.fibre (t,q.val)).gamma Y :=
    (L.mapped_frame (o := K.orientation.fibre (t,q.val)) (e := e) he).1
  have ha := (K.slots q he).spatial
  rw [curvature_value,f.scalar_eq,f.cutLift_apply,f.cutLift_apply] at ha
  change a.smooth.four (t,q.val) (0,X 0) (0,X 1) (0,X 0) (0,X 1) = -f.rho (t,q.val) at ha
  have hg := (C.spatial_embedding c).gauss q (e 0) (e 1) (e 0) (e 1)
  let H := (C.spatial_embedding c).form q
  change (a.riemannian t t.property).four q.val (X 0) (X 1) (X 0) (X 1) =
    C.K q e - 1 * (H (e 0) (e 0) * H (e 1) (e 1) - H (e 0) (e 1) * H (e 1) (e 0)) at hg
  rw [← ha, slice_gauss (t := t) (p := q.val), hg, one_mul, sub_add_eq_add_sub, add_sub_assoc,
    (f.traces hp hy).1, (f.traces hp hy).2, f.screen.pair_sum hp hy]
  let u := fun i j => bilinear (f.chi (t,q.val)) (Y i) (Y j)
  let v := fun i j => bilinear (f.chiBar (t,q.val)) (Y i) (Y j)
  have hk (i j) : a.second t q.val (X i) (X j) = -(u i j + v i j) / 2 :=
    f.slice_form t q _ _
  have hd (i j) : H (e i) (e j) = (v i j - u i j) / 2 := f.level_form t q _ _
  simp only [hk,hd]
  exact congrArg (C.K q e + ·) (det_pair u v (f.phase.chi_symm hp _ _) (f.chiBar_symm hp _ _))

end Cut
end Curvature.Optical.Negative
