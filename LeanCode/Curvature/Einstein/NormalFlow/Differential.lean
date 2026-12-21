import Curvature.Einstein.NormalFlow.Maps

/-!
# Differential and block metric of the normal map

For `st:einstein-c:flow`, the spacetime chart has the original
clock as its time component. Its time column is the normal
velocity, orthogonal to the entire positive spatial block.
-/

open Filter Module Set Metric Matrix
open scoped ENNReal Matrix.Norms.L2Operator ContDiff Topology Real
noncomputable section

namespace Curvature.Einstein.NormalFlow
open Sobolev (axis)
open CanonicalSlab (metric_pair)

open Optical

def sliceMetric (T : ℝ) (U : Set SpatialVector) (g : X → Sym 4) (p : Base) :
    Chart.Form SpatialVector :=
  pullForm ((fderiv ℝ (Z T U g) p).comp (ContinuousLinearMap.inr ℝ ℝ SpatialVector))
    (metric g (Z T U g p))

theorem sliceMetric_apply (T : ℝ) (U : Set SpatialVector) (g : X → Sym 4)
    (p : Base) (u v : SpatialVector) :
    sliceMetric T U g p u v = metric g (Z T U g p)
      (fderiv ℝ (Z T U g) p (0,u)) (fderiv ℝ (Z T U g) p (0,v)) := rfl

namespace Setting

variable {L T δ s t : ℝ} {U : Set SpatialVector} {g : X → Sym 4}
    {x : SpatialVector} {p : Base} {z : X} (P : Setting L T U g)

include P

theorem derivative (hp : p ∈ source L T δ U) :
    DifferentiableAt ℝ (Z T U g) p :=
  ((P.smooth_Z δ).contDiffAt ((source_open _ _ _ _).mem_nhds hp)).differentiableAt (by simp)

theorem invertible (hp : p ∈ source L T δ U) : (fderiv ℝ (Z T U g) p).IsInvertible := by
  let z := Z T U g p
  have hz : z ∈ target L T δ U g := (P.chart δ).map_source hp
  have hf := (P.derivative hp).hasFDerivAt
  have hi := (((P.smooth_inverse δ).contDiffAt ((P.target_open δ).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hl : inverse T U g ∘ Z T U g =ᶠ[𝓝 p] id :=
    ((source_open _ _ _ _).eventually_mem hp).mono fun _ h => P.left_inv h
  have hr : Z T U g ∘ inverse T U g =ᶠ[𝓝 z] id :=
    ((P.target_open δ).eventually_mem hz).mono fun _ h => P.right_inv h
  have he := (hi.comp p hf).fderiv
  rw [hl.fderiv_eq (𝕜 := ℝ),fderiv_id] at he
  have hf' : HasFDerivAt (Z T U g) (fderiv ℝ (Z T U g) p) (inverse T U g z) := by
    rw [show inverse T U g z = p from P.left_inv hp]
    exact hf
  have he' := (hf'.comp z hi).fderiv
  rw [hr.fderiv_eq (𝕜 := ℝ),fderiv_id] at he'
  exact ContinuousLinearMap.IsInvertible.of_inverse he'.symm he.symm

theorem Z_derivative (hp : p ∈ source L T δ U) :
    HasDerivAt (fun r => Z T U g (r,p.2)) (V g (Z T U g p)) p.1 := by
  have hq : (p.1,Y T U g p) ∈ box T U := point_mem.mp (P.Z_mem hp)
  have he : point 1 (W g (p.1,Y T U g p)) = V g (Z T U g p) := P.V_decomposition hq
  rw [← he]
  exact spacetime.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (P.Y_derivative hp))

theorem Z_column (hp : p ∈ source L T δ U) :
    fderiv ℝ (Z T U g) p (1,0) = V g (Z T U g p) := by
  have he := (P.derivative hp).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ p.2))
  exact he.unique (P.Z_derivative hp)

theorem clock_column (hp : p ∈ source L T δ U) (v : Base) :
    fderiv ℝ (Z T U g) p v 0 = v.1 := by
  let projection := EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)
  have h : HasFDerivAt Prod.fst (projection.comp (fderiv ℝ (Z T U g) p)) p :=
    projection.hasFDerivAt.comp p (P.derivative hp).hasFDerivAt
  exact DFunLike.congr_fun (h.unique hasFDerivAt_fst) v

theorem spatial_positive (hz : z ∈ slab T U) {w : X} (ht : w 0 = 0) (hn : w ≠ 0) :
    0 < metric g z w w := by
  have hh : (spacePart w).ofLp ≠ 0 := by
    intro he
    have hu : spacePart w = 0 := WithLp.ofLp_injective 2 he
    apply hn
    rw [← point_spacePart w,ht,hu]
    ext i
    cases i using Fin.cases <;> simp
  have h := ((canonical P.bound).signature (P.values hz)).2.2.2.dotProduct_mulVec_pos hh
  rw [metric_pair,CanonicalData.pairing,dotProduct,Fin.sum_univ_succ]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ (n := 3),ht,zero_mul,mul_zero,zero_add]
  rw [star_trivial] at h
  exact h

theorem slice_positive (hp : p ∈ source L T δ U) (u : SpatialVector) (hu : u ≠ 0) :
    0 < sliceMetric T U g p u u := by
  rw [sliceMetric_apply]
  exact P.spatial_positive (P.Z_mem hp) (P.clock_column hp (0,u))
    ((map_ne_zero_iff _ (P.invertible hp).injective).mpr fun h => hu (congrArg Prod.snd h))

theorem block_metric (hp : p ∈ source L T δ U) (u v : Base) :
    metric g (Z T U g p) (fderiv ℝ (Z T U g) p u) (fderiv ℝ (Z T U g) p v) =
      -(lapse g (Z T U g p)) ^ 2 * u.1 * v.1 + sliceMetric T U g p u.2 v.2 := by
  let D := fderiv ℝ (Z T U g) p
  let z := Z T U g p
  have hz : z ∈ slab T U := P.Z_mem hp
  have hd (w : Base) : D w = (w.1 * lapse g z) • normal g z + D (0,w.2) := by
    rw [mul_smul,← P.V_eq (show z ∈ slab T U from hz),show V g z = D (1,0) from (P.Z_column hp).symm]
    change D w = w.1 • D (1,0) + D (0,w.2)
    rw [← map_smul,← map_add]
    simp
  have hn (w : SpatialVector) : metric g z (normal g z) (D (0,w)) = 0 := by
    rw [P.normal_pair hz (D (0,w)),show D (0,w) 0 = 0 from P.clock_column hp _,mul_zero]
  have hn' (w : SpatialVector) : metric g z (D (0,w)) (normal g z) = 0 :=
    (P.metric_on.symm _ hz _ _).trans (hn w)
  rw [sliceMetric_apply]
  change metric g z (D u) (D v) = -(lapse g z)^2 * u.1 * v.1 +
    metric g z (D (0,u.2)) (D (0,v.2))
  rw [hd u,hd v]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,
    smul_eq_mul,hn,hn',P.normal_unit hz]
  ring

end Setting
end Curvature.Einstein.NormalFlow
