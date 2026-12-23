import Curvature.Optical.Alignment.Screen
import Curvature.Optical.Buffer.Angular.OrdinaryNormal
import Curvature.Optical.MassiveShear.FaceConnection
import Curvature.Optical.Planar.Transition

/-!
# The connection of the parallel frame along a face

For Lemmas `st:fd115-3:normal-coefficients`, `st:fd115-3:shear-equation` and `st:fd115-3:shear`.
In the labels of a face the time derivative of the chart is `nL`, and the derivatives along the
labels are the section vectors. The covariant derivative of the parallel frame has no screen part in
time. Along a section its screen part is the Levi-Civita connection of the section metric. The frame
at time zero is an arbitrary orthonormal frame.
-/

open Filter Module Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open IsManifold (chart_mem_maximalAtlas)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (metric_slice)
open Parabolic (spatialDeriv)
open Slab (side)
open Strategy.Provisional
open Transported (Along.At Along.cov Along.tangent)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S : ℝ}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)
local notation "𝓨" => side (Icc (0:ℝ) S) Space

/-- The connection of the slab in the coordinates of `ℝ³`. -/
def slabConn (T : TransportedDatum S) : Event → Event →L[ℝ] Event →L[ℝ] Event :=
  T.slab.ΓIn (chartAt Space (0 : Space))

variable {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {z : ℝ × R₂}

theorem cov_flat (p : Event) (Y : Event → Event) (X : Event) :
    T.slab.cov p Y X = fderivWithin ℝ Y 𝓨 p X + slabConn T p X (Y p) := by
  rw [NormalSlab.cov,NormalSlab.covIn,rep_space]
  rfl

theorem time_line (y : R₂) : MapsTo (fun r : ℝ => ((r,y) : ℝ × R₂)) (Icc 0 S) 𝓧 :=
  fun _ hr => ⟨hr,mem_univ _⟩

section Chart
variable (C : FaceChart T σ θ) (c : ℝ)

theorem face_smooth : ContDiffOn ℝ ∞ (C.face c) 𝓧 :=
  contDiff_fst.contDiffOn.prodMk (C.smooth.smooth.comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
      fun _ hz => ⟨hz.1,mem_univ _⟩)

theorem lift_smooth : ContDiffOn ℝ ∞ (FaceSetting.lift C c) 𝓧 := by
  have h : Slab.Smooth (Icc 0 S) (spatialDeriv C.X) := fun z hz => (C.smooth z hz).spatial
  have h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × R₂ => spatialDeriv C.X (z.1,(c,z.2))) 𝓧 :=
    h.smooth.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
      fun _ hz => ⟨hz.1,mem_univ _⟩
  exact contDiffOn_const.clm_comp (h₁.clm_comp contDiffOn_const)

theorem slab_nontrivial (T : TransportedDatum S) : (Icc (0:ℝ) S).Nontrivial :=
  ⟨0,left_mem_Icc.mpr T.pos.le,S,right_mem_Icc.mpr T.pos.le,T.pos.ne⟩

/-- The chart of the face satisfies the hypotheses for differentiation along a map. -/
theorem face_along (hz : z ∈ 𝓧) :
    Along.At 𝓧 𝓨 (C.face c) T.slab.metric (slabConn T) z where
  src := Slab.unique ordConnected_Icc (slab_nontrivial T)
  tgt := Slab.unique ordConnected_Icc (slab_nontrivial T)
  mem := hz
  acc := by
    rw [interior_prod_eq,interior_univ,interior_Icc,closure_prod_eq,closure_univ,
      closure_Ioo T.pos.ne]
    exact hz
  maps _ hy := ⟨hy.1,mem_univ _⟩
  chart := face_smooth C c z hz
  metric := by
    have h := (T.slab.chart (Θ := ℝ)
      (chart_mem_maximalAtlas (I := 𝓘(ℝ,Space)) (n := ∞) (0 : Space)) isOpen_univ).smooth_g
    change ContDiffOn ℝ ∞ (T.slab.metricIn (chartAt Space (0 : Space))) _ at h
    rw [metricIn_space] at h
    exact (((h.mono fun p hp => ⟨hp,mem_univ _,mem_univ _⟩ : ContDiffOn ℝ ∞ T.slab.metric 𝓨)
      (C.face c z) ⟨hz.1,mem_univ _⟩).differentiableWithinAt (by simp))
  symmetric := by
    filter_upwards [self_mem_nhdsWithin] with p hp u v
    exact ((T.phase σ).laws hp.1 (mem_univ θ)).symm u v
  inverse := ((T.phase σ).laws (p := C.face c z) hz.1 (mem_univ θ)).invertible
  connection u v := by
    rw [slabConn,NormalSlab.ΓIn,metricIn_space]
    rfl

/-- The derivatives of the chart along the labels are the section vectors. -/
theorem face_tangent_space (hz : z ∈ 𝓧) (w : R₂) :
    fderivWithin ℝ (C.face c) 𝓧 z (0,w) = FaceSetting.lift C c z w := by
  obtain ⟨t,y⟩ := z
  have ht : t ∈ Icc 0 S := hz.1
  have h := (MassiveShear.Face.fderiv_section (S := S) ht
    ((face_smooth C c (t,y) hz).differentiableWithinAt (by simp)) w).2
  refine h.trans ?_
  have h₁ : HasFDerivAt (fun q : FaceLabels => C.X (t,q)) (spatialDeriv C.X (t,(c,y))) (c,y) :=
    ((C.smooth.spatial ht).differentiable (by simp) (c,y)).hasFDerivAt
  have h₂ := (hasFDerivAt_const t y).prodMk (h₁.comp y (hasFDerivAt_prodMk_right c y))
  have h₃ : fderiv ℝ (fun x => C.face c (t,x)) y = _ := h₂.fderiv
  rw [h₃]
  rfl

/-- The time derivative of the chart is `nL`. -/
theorem face_tangent_time (hz : z ∈ 𝓧) : fderivWithin ℝ (C.face c) 𝓧 z (1,0) =
    T.slab.n (C.face c z) • (T.phase σ).L (C.face c z) θ := by
  obtain ⟨t,y⟩ := z
  have ht : t ∈ Icc 0 S := hz.1
  have hl : HasDerivWithinAt (fun r : ℝ => ((r,y) : ℝ × R₂)) (1,0) (Icc 0 S) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ y)
  have h₁ := ((face_smooth C c (t,y) hz).differentiableWithinAt
    (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t hl (time_line y)
  have h₂ : HasDerivWithinAt (fun r => C.face c (r,y))
      (1,rayVelocity T σ θ (t,C.X (t,(c,y)))) (Icc 0 S) t :=
    (hasDerivWithinAt_id t _).prodMk (C.velocity (c,y) t ht)
  refine ((uniqueDiffOn_Icc T.pos t ht).eq_deriv _ h₁ h₂).trans ?_
  have hn := (T.slab.positive t ht (C.X (t,(c,y)))).ne'
  change _ = T.slab.n (C.face c (t,y)) •
    (T.slab.T (C.face c (t,y)) + (T.phase σ).N (C.face c (t,y)) θ)
  rw [T.phase_N (p := C.face c (t,y)) ht]
  refine Prod.ext ?_ ?_
  · change 1 = T.slab.n (C.face c (t,y)) * ((T.slab.n (C.face c (t,y)))⁻¹ + 0)
    rw [add_zero]
    exact (mul_inv_cancel₀ hn).symm
  · change _ = T.slab.n (C.face c (t,y)) • ((0:Space) + T.V σ (C.face c (t,y)) θ)
    rw [zero_add]
    rfl

theorem lift_mem_plane (hz : z.1 ∈ Icc 0 S) (w : R₂) :
    FaceSetting.lift C c z w ∈ (T.phase σ).plane (C.face c z) θ := by
  have h : FaceSetting.lift C c z w = ∑ a : Fin 2,
      (EuclideanSpace.basisFun (Fin 2) ℝ).repr w a • C.tangent (z.1,(c,z.2)) a := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr w,map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul (FaceSetting.lift C c z) _ _
  rw [h]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (C.tangent_plane hz (c,z.2) a)

theorem lift_proj (hz : z.1 ∈ Icc 0 S) (w : R₂) :
    (T.phase σ).proj (C.face c z) θ (FaceSetting.lift C c z w) = FaceSetting.lift C c z w :=
  ((T.phase σ).plane_proj (p := C.face c z) hz (mem_univ θ)).mp (lift_mem_plane C c hz w)

theorem null_lift (hz : z.1 ∈ Icc 0 S) (w : R₂) :
    T.slab.metric (C.face c z) ((T.phase σ).L (C.face c z) θ) (FaceSetting.lift C c z w) = 0 := by
  obtain ⟨h₁,h₂⟩ := (T.phase σ).mem_plane.mp (lift_mem_plane C c hz w)
  change T.slab.metric (C.face c z) (T.slab.T (C.face c z) + (T.phase σ).N (C.face c z) θ) _ = 0
  rw [map_add,add_apply,h₁,h₂,add_zero]

end Chart

namespace FaceSetting
variable {C : FaceChart T σ θ} {c K : ℝ} (Q : FaceSetting C c K)

theorem metric_lift (hz : z ∈ 𝓧) (u w : R₂) :
    T.slab.metric (C.face c z) (lift C c z u) (lift C c z w) = (Q.A.P z.1).g z.2 u w := by
  rw [metric_slice]
  change -(T.slab.n (C.face c z))^2 * 0 * 0 + T.slab.slice (C.face c z)
    (spatialDeriv C.X (z.1,(c,z.2)) (0,u)) (spatialDeriv C.X (z.1,(c,z.2)) (0,w)) = _
  rw [mul_zero,zero_add]
  exact (Q.metric z.1 hz.1 z.2 u w).symm

/-- The derivative of a tangent field of the sections along the face. -/
theorem cov_lift (hz : z ∈ 𝓧) {Y : ℝ × R₂ → R₂} (hY : DifferentiableWithinAt ℝ Y 𝓧 z)
    (V : ℝ × R₂) :
    Along.cov 𝓧 (C.face c) (slabConn T) V (fun y => lift C c y (Y y)) z =
      Along.cov 𝓧 (C.face c) (slabConn T) V (fun y => lift C c y (Y z)) z +
        lift C c z (fderivWithin ℝ Y 𝓧 z V) := by
  have hu := (face_along C c hz).src z hz
  have hd := ((lift_smooth C c z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h₁ := (hd.clm_apply hY.hasFDerivWithinAt).fderivWithin hu
  have h₂ := (hd.clm_apply (hasFDerivWithinAt_const (Y z) z _)).fderivWithin hu
  rw [Along.cov,Along.cov,h₁,h₂]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,zero_add]
  abel

/-- In time the derivative of a section vector is the second form, times the lapse. -/
theorem cov_time (hz : z ∈ 𝓧) (u w : R₂) : T.slab.metric (C.face c z)
    (Along.cov 𝓧 (C.face c) (slabConn T) (1,0) (fun y => lift C c y u) z) (lift C c z w) =
      (Q.A.P z.1).g z.2 (Q.A.B z u) w := by
  have hp : (C.face c z).1 ∈ Icc 0 S := hz.1
  have hn : DifferentiableWithinAt ℝ (fun y => T.slab.n (C.face c y)) 𝓧 z :=
    ((T.slab.lapse_smoothWithin hp).comp z (face_smooth C c z hz)
      fun y hy => ⟨hy.1,mem_univ _⟩).differentiableWithinAt (by simp)
  have hL : DifferentiableWithinAt ℝ (fun q => (T.phase σ).L q θ) 𝓨 (C.face c z) :=
    ((Buffer.vector_contDiff ((T.phase σ).smooth_L (mem_univ θ))) _
      ⟨hp,mem_univ _⟩).differentiableWithinAt (by simp)
  have ht : Along.tangent 𝓧 (C.face c) (1,0) =ᶠ[𝓝[𝓧] z]
      fun y => T.slab.n (C.face c y) • (T.phase σ).L (C.face c y) θ := by
    filter_upwards [self_mem_nhdsWithin] with y hy using face_tangent_time C c hy
  have h := (face_along C c hz).scaled hn hL ht (0,u)
  have he : EqOn (fun y => lift C c y u) (Along.tangent 𝓧 (C.face c) (0,u)) 𝓧 :=
    fun y hy => (face_tangent_space C c hy u).symm
  have hs : Along.cov 𝓧 (C.face c) (slabConn T) (1,0) (fun y => lift C c y u) z =
      Along.cov 𝓧 (C.face c) (slabConn T) (1,0) (Along.tangent 𝓧 (C.face c) (0,u)) z := by
    rw [Along.cov,Along.cov,fderivWithin_congr he (he hz)]
    exact congrArg (_ + ·) (congrArg _ (he hz))
  have hl : Along.tangent 𝓧 (C.face c) (0,u) z = lift C c z u := face_tangent_space C c hz u
  rw [hs,h,hl,← cov_flat (T := T) (C.face c z) (fun q => (T.phase σ).L q θ) (lift C c z u),
    map_add,add_apply,map_smul,smul_apply,null_lift C c hz.1,smul_zero,zero_add,map_smul,
    smul_apply]
  refine Eq.trans ?_ (Q.connection z.1 hz.1 z.2 u w).symm
  refine congrArg (T.slab.n (C.face c z) * ·) ?_
  change _ = T.slab.metric (C.face c z) (T.slab.cov (C.face c z) (fun q => (T.phase σ).L q θ)
    ((T.phase σ).proj (C.face c z) θ (lift C c z u)))
      ((T.phase σ).proj (C.face c z) θ (lift C c z w))
  rw [lift_proj C c hz.1,lift_proj C c hz.1]

/-- The connection of the parallel frame along the face. -/
def faceConn (z V : ℝ × R₂) (i k : Fin 2) : ℝ :=
  T.slab.metric (C.face c z) (Along.cov 𝓧 (C.face c) (slabConn T) V (fun y => Q.screen y i) z)
    (Q.screen z k)

theorem frame_diff (hz : z ∈ 𝓧) (i : Fin 2) :
    DifferentiableWithinAt ℝ (fun y : ℝ × R₂ => Q.A.e y.1 y.2 i) 𝓧 z :=
  (Q.A.smooth i z hz).differentiableWithinAt (by simp)

theorem cov_screen (hz : z ∈ 𝓧) (V : ℝ × R₂) (i : Fin 2) :
    Along.cov 𝓧 (C.face c) (slabConn T) V (fun y => Q.screen y i) z =
      Along.cov 𝓧 (C.face c) (slabConn T) V (fun y => lift C c y (Q.A.e z.1 z.2 i)) z +
        lift C c z (fderivWithin ℝ (fun y : ℝ × R₂ => Q.A.e y.1 y.2 i) 𝓧 z V) :=
  cov_lift hz (Q.frame_diff hz i) V

/-- The frame is parallel in time. -/
theorem faceConn_time (hz : z ∈ 𝓧) (i k : Fin 2) : Q.faceConn z (1,0) i k = 0 := by
  obtain ⟨t,y⟩ := z
  have ht : t ∈ Icc 0 S := hz.1
  have hl : HasDerivWithinAt (fun r : ℝ => ((r,y) : ℝ × R₂)) (1,0) (Icc 0 S) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ y)
  have h₁ := (Q.frame_diff hz i).hasFDerivWithinAt.comp_hasDerivWithinAt t hl
    (time_line y)
  have he : fderivWithin ℝ (fun y : ℝ × R₂ => Q.A.e y.1 y.2 i) 𝓧 (t,y) (1,0) =
      -Q.A.B (t,y) (Q.A.e t y i) :=
    (uniqueDiffOn_Icc T.pos t ht).eq_deriv _ h₁ (Q.A.basis_time ht y i)
  rw [faceConn,Q.cov_screen hz,map_add,add_apply,he]
  refine (congrArg₂ (· + ·) (Q.cov_time hz _ (Q.A.e t y k))
    (Q.metric_lift hz _ (Q.A.e t y k))).trans ?_
  rw [map_neg,neg_apply,add_neg_cancel]

/-- The connection of a constant tangent field along a section is the one of its metric. -/
theorem cov_section {t : ℝ} (ht : t ∈ Icc 0 S) (y v u w : R₂) :
    T.slab.metric (C.face c (t,y)) (Along.cov 𝓧 (C.face c) (slabConn T) (0,v)
      (fun y => lift C c y u) (t,y)) (lift C c (t,y) w) =
        (Q.A.P t).g y (Curvature.Chart.christoffel (Q.A.P t).g y v u) w := by
  have hz : (t,y) ∈ 𝓧 := ⟨ht,mem_univ _⟩
  have hA := face_along C c hz
  let P := Q.A.P t
  let b (v u w : R₂) := T.slab.metric (C.face c (t,y)) (Along.cov 𝓧 (C.face c) (slabConn T) (0,v)
    (fun y => lift C c y u) (t,y)) (lift C c (t,y) w)
  have hs (v u : R₂) : Along.cov 𝓧 (C.face c) (slabConn T) (0,v) (fun y => lift C c y u) (t,y) =
      Along.cov 𝓧 (C.face c) (slabConn T) (0,v) (Along.tangent 𝓧 (C.face c) (0,u)) (t,y) := by
    have he : EqOn (fun y => lift C c y u) (Along.tangent 𝓧 (C.face c) (0,u)) 𝓧 :=
      fun y hy => (face_tangent_space C c hy u).symm
    rw [Along.cov,Along.cov,fderivWithin_congr he (he hz)]
    exact congrArg (_ + ·) (congrArg _ (he hz))
  have hb (v u w : R₂) : b v u w = b u v w := by
    have h := hA.torsion (0,v) (0,u)
    rw [← hs,← hs] at h
    exact congrArg (fun Y => T.slab.metric (C.face c (t,y)) Y (lift C c (t,y) w)) h
  have hl (u : R₂) : DifferentiableWithinAt ℝ (fun y => lift C c y u) 𝓧 (t,y) :=
    ((lift_smooth C c (t,y) hz).differentiableWithinAt (by simp)).clm_apply
      (differentiableWithinAt_const u)
  have hγ : DifferentiableWithinAt ℝ (fun z : ℝ × R₂ => (Q.A.P z.1).g z.2) 𝓧 (t,y) :=
    (Q.A.metric (t,y) hz).differentiableWithinAt (by simp)
  have hp (v u w : R₂) : fderiv ℝ P.g y v u w = b v u w + b v w u := by
    have h := hA.pairing (0,v) (hl u) (hl w)
    have he : EqOn (fun y => T.slab.metric (C.face c y) (lift C c y u) (lift C c y w))
        (fun y => (Q.A.P y.1).g y.2 u w) 𝓧 := fun y hy => Q.metric_lift hy u w
    rw [fderivWithin_congr he (he hz)] at h
    have h₁ := MassiveShear.Face.fderiv_section (S := S) ht hγ v
    have h₂ : fderivWithin ℝ (fun y : ℝ × R₂ => (Q.A.P y.1).g y.2 u w) 𝓧 (t,y) (0,v) =
        fderivWithin ℝ (fun z : ℝ × R₂ => (Q.A.P z.1).g z.2) 𝓧 (t,y) (0,v) u w := by
      have h := ((hγ.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const u _ _)).clm_apply
        (hasFDerivWithinAt_const w _ _)).fderivWithin (hA.src _ hz)
      rw [h]
      simp
    rw [h₂] at h
    refine (congrArg (fun A : R₂ →L[ℝ] R₂ →L[ℝ] ℝ => A u w) h₁.2).symm.trans (h.trans
      (congrArg (_ + ·) ?_))
    exact hA.symm _ _
  have hk := P.chart.christoffel_lower (mem_univ y) v u w
  change b v u w = P.g y (Curvature.Chart.christoffel P.g y v u) w
  rw [hk,hp,hp,hp]
  linarith [hb v u w,hb v w u,hb u w v]

/-- Along a section the connection of the frame is the one of the leaf. -/
theorem faceConn_space {t : ℝ} (ht : t ∈ Icc 0 S) (y w : R₂) (i k : Fin 2) :
    Q.faceConn (t,y) (0,w) i k = (Q.A.leaf t ht).omega y w k i := by
  have hz : (t,y) ∈ 𝓧 := ⟨ht,mem_univ _⟩
  rw [faceConn,Q.cov_screen hz,map_add,add_apply]
  refine (congrArg₂ (· + ·) (Q.cov_section ht y w _ (Q.A.e t y k))
    (Q.metric_lift hz _ (Q.A.e t y k))).trans ?_
  have h : fderivWithin ℝ (fun y : ℝ × R₂ => Q.A.e y.1 y.2 i) 𝓧 (t,y) (0,w) =
      fderiv ℝ (fun x => Q.A.e t x i) y w :=
    (MassiveShear.Face.fderiv_section (S := S) ht (Q.frame_diff hz i) w).2
  rw [h]
  change _ = (Q.A.P t).g y (fderiv ℝ (fun x => Q.A.e t x i) y w +
    Curvature.Chart.christoffel (Q.A.P t).g y w (Q.A.e t y i)) (Q.A.e t y k)
  rw [map_add,add_apply,add_comm]

end FaceSetting
end Curvature.Optical.Alignment
