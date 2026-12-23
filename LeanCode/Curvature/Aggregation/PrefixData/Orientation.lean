import Curvature.Initial.SignedChart.Sign
import Curvature.Strategy.Provisional.GraphOrientation
import Curvature.Strategy.Provisional.Orientation

/-!
# Oriented projection bases

For field (2) of `st:zp-s147:prefix-data`. The graph labels of a projection basis `a` of `ω^⊥` are
positive in the screen orientation exactly when `(-ω,a₁,a₂)` is positive in the spatial frame of
the product. The seed is affine for `|x| ≥ 3/2`, so the sign can be read off at one such point of
the cap. The test involves the vectors only. It is the same for the plus sign at `-ω` and the
minus sign at `ω`, and near every angle a smooth local basis satisfies it.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere planeAt planeAt_eq)
open NormalFoliation.OrientedVolume (timeFirst det_cons)
open Optical.Lapse (Framed)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (AngularBasis SmoothFrame exists_smoothFrame)
open Parabolic (spatialDeriv)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "std" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {S Λ : ℝ} (B : Framed S)

/-- The matrix of the functionals `-ν,a,b` in the spatial frame at the origin. -/
def planeMatrix (ν a b : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  .of fun i j => ⟪(![-ν,a,b] : Fin 3 → Space) i,(originFrame B j : Space)⟫

/-- The orientation of `(-ν,a,b)` in the spatial frame of the product. -/
def planeSign (ν a b : Space) : ℝ := (planeMatrix B ν a b).det

theorem planeSign_neg (ν a b : Space) : planeSign B ν a (-b) = -planeSign B ν a b := by
  simp only [planeSign,Matrix.det_fin_three,planeMatrix,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,inner_neg_left]
  ring

/-- The product of the matrix with the coordinates of three vectors. -/
private theorem planeSign_mul (ν a b : Space) (u : Fin 3 → Space) :
    planeSign B ν a b * (originFrame B).det u =
      (Matrix.of fun i k => ⟪(![-ν,a,b] : Fin 3 → Space) i,u k⟫).det := by
  rw [planeSign,Basis.det_apply,← Matrix.det_mul]
  congr 1
  ext i k
  rw [Matrix.mul_apply,Matrix.of_apply]
  conv_rhs => rw [← (originFrame B).sum_repr (u k),inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right,mul_comm]
  rfl

theorem planeSign_ne {θ : Sphere} (a : AngularBasis θ) : planeSign B θ (a 0) (a 1) ≠ 0 := by
  have hθ (i : Fin 2) : ⟪θ.val,(a i : Space)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp ((planeAt_eq θ).le (a i).property)
  have ha (i j : Fin 2) : ⟪(a i : Space),(a j : Space)⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp a.orthonormal i j
  have hs (i : Fin 2) : ‖(a i : Space)‖ = 1 := a.orthonormal.1 i
  have h := planeSign_mul B θ (a 0) (a 1) ![-θ.val,a 0,a 1]
  have h₁ : (Matrix.of fun i k => ⟪(![-θ.val,a 0,a 1] : Fin 3 → Space) i,
      (![-θ.val,a 0,a 1] : Fin 3 → Space) k⟫).det = 1 := by
    simp [Matrix.det_fin_three,hθ,ha,hs,real_inner_comm θ.val]
  rw [h₁] at h
  exact fun h₀ => by simp [h₀] at h

/-- The reversed basis has the same first vector and the opposite second vector. -/
theorem reverseBasis_apply {θ : Sphere} (a : AngularBasis θ) :
    (reverseBasis a 0 : Space) = a 0 ∧ (reverseBasis a 1 : Space) = -(a 1 : Space) :=
  ⟨ext_inner_right ℝ fun x => congrArg (fun y : R₂ => y 0) (reverse_coordinates a x),
    ext_inner_right ℝ fun x => (congrArg (fun y : R₂ => y 1) (reverse_coordinates a x)).trans
      (show -⟪(a 1 : Space),x⟫ = _ from (inner_neg_left _ _).symm)⟩

theorem planeSign_reverse {θ : Sphere} (a : AngularBasis θ) :
    planeSign B θ (reverseBasis a 0) (reverseBasis a 1) = -planeSign B θ (a 0) (a 1) := by
  rw [(reverseBasis_apply a).1,(reverseBasis_apply a).2,planeSign_neg]

/-- Every projection plane has an orthonormal basis of positive sign. -/
theorem exists_planeBasis (θ : Sphere) : ∃ a : AngularBasis θ, 0 < planeSign B θ (a 0) (a 1) := by
  let a := Optical.PhaseSlab.planeBasis θ
  rcases (planeSign_ne B a).lt_or_gt with h | h
  · exact ⟨reverseBasis a,(planeSign_reverse B a).symm ▸ neg_pos.mpr h⟩
  · exact ⟨a,h⟩

/-- Near every angle there are smooth bases of the tangent planes of positive sign. -/
theorem exists_orientedFrame (θ : Sphere) : ∃ (O : Set Sphere) (e : ∀ ν : Sphere, AngularBasis ν),
    θ ∈ O ∧ SmoothFrame O e ∧ ∀ ν ∈ O, 0 < planeSign B ν (e ν 0) (e ν 1) := by
  obtain ⟨O,e,hθ,he⟩ := exists_smoothFrame θ
  have hc : ContinuousOn (fun ν : Sphere => planeSign B ν (e ν 0) (e ν 1)) O := by
    simp only [planeSign,Matrix.det_fin_three,planeMatrix,Matrix.of_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val]
    have h₀ : ContinuousOn (fun ν : Sphere => -ν.val) O := continuous_subtype_val.neg.continuousOn
    have h₁ := (he.smooth 0).continuousOn
    have h₂ := (he.smooth 1).continuousOn
    fun_prop
  rcases (planeSign_ne B (e θ)).lt_or_gt with h | h
  · refine ⟨O ∩ (fun ν : Sphere => planeSign B ν (e ν 0) (e ν 1)) ⁻¹' Iio 0,
      fun ν => reverseBasis (e ν),⟨hθ,h⟩,⟨hc.isOpen_inter_preimage he.isOpen isOpen_Iio,
        fun i => ?_⟩,fun ν hν => (planeSign_reverse B (e ν)).symm ▸ neg_pos.mpr hν.2⟩
    fin_cases i
    · exact ((he.smooth 0).mono inter_subset_left).congr fun ν _ => (reverseBasis_apply (e ν)).1
    · exact ((he.smooth 1).mono inter_subset_left).neg.congr
        fun ν _ => (reverseBasis_apply (e ν)).2
  · exact ⟨O ∩ (fun ν : Sphere => planeSign B ν (e ν 0) (e ν 1)) ⁻¹' Ioi 0,e,⟨hθ,h⟩,
      ⟨hc.isOpen_inter_preimage he.isOpen isOpen_Ioi,
        fun i => (he.smooth i).mono inter_subset_left⟩,fun ν hν => hν.2⟩

section Charts

variable {B} {d : ℝ} (G : Geometry S d)

/-- The product volume of `T`, a spatial vector and two further spatial vectors is a positive
multiple of their determinant in the frame at the origin. -/
theorem slabVolume_spatial {z : ℝ × Space} (hz : z.1 ∈ Icc 0 S) : ∃ r : ℝ, 0 < r ∧
    ∀ u : Fin 3 → Space, G.product.volume (oriented G.toFramed) z
      (Fin.cons ((G.n z)⁻¹,0) fun i => (0,u i)) = r * (originFrame G.toFramed).det u := by
  have hs : z ∈ Optical.Lapse.slab S := ⟨hz,mem_univ _⟩
  have hv : G.product.volume (oriented G.toFramed) z = (G.frame z).det := by
    refine Bel.volume_frame ?_ rfl
    rw [Optical.AngularGeometry.NormalSlab.flat_form (D := G.product) hz]
    exact G.ortho z hs
  have hp := (Basis.orientation_eq_iff_det_pos _ _).mp (frame_oriented G.toFramed hs)
  refine ⟨((timeFirst (originFrame G.toFramed)).det (G.frame z))⁻¹ * (G.n z)⁻¹,
    mul_pos (inv_pos.mpr hp) (inv_pos.mpr (G.n_pos hs)),fun u => ?_⟩
  rw [hv,mul_assoc,← det_cons,
    (timeFirst (originFrame G.toFramed)).det.eq_smul_basis_det (G.frame z),
    AlternatingMap.smul_apply,smul_eq_mul,AlternatingMap.smul_apply,smul_eq_mul,Basis.det_self,
    mul_one,inv_mul_cancel_left₀ hp.ne']

/-- The labels of the basis `a` are positive in the screen orientation if and only if `(-ν,a₁,a₂)`
has positive sign, when the increasing phase is `-x·ν` in the exterior of the cap. -/
theorem positive_iff_sign (h : UniformDatum G.transported Λ) {σ : Sign} {θ : Sphere} {ν : Space}
    (hv : ∀ x : Space, 3/2 ≤ ‖x‖ → G.transported.v σ (0,x) θ = -⟪x,ν⟫) (a : AngularBasis θ)
    (C : FaceChart G.transported σ θ)
    (hC : ∀ x, C.inverse (0,x) = graphLabels G.transported σ a x) :
    C.Positive (oriented G.toFramed) ↔ 0 < planeSign G.toFramed ν (a 0) (a 1) := by
  let T := G.transported
  have h0 := zero_time T
  let x : Space := EuclideanSpace.single 0 2
  have hx : 3/2 < ‖x‖ := by
    have h₂ : ‖x‖ = 2 := by simp [x]
    rw [h₂]
    norm_num
  let q := C.inverse (0,x)
  have hq : C.X (0,q) = x := C.slices.left 0 h0 x
  -- the differential of the labels
  have hm (w : Space) : T.momentum σ (0,x) θ w = -⟪w,ν⟫ := by
    have he : (fun y : Space => T.v σ (0,y) θ) =ᶠ[𝓝 x] fun y => -⟪y,ν⟫ := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact hv y (le_of_lt hy)
    have hd : HasFDerivAt (fun y : Space => -⟪y,ν⟫) (-innerSL ℝ ν) x := by
      refine ((innerSL ℝ ν).hasFDerivAt.neg).congr_of_eventuallyEq (.of_forall fun y => ?_)
      exact congrArg Neg.neg (real_inner_comm _ _)
    change fderiv ℝ (fun y : Space => T.v σ (0,y) θ) x w = _
    rw [he.fderiv_eq,hd.fderiv]
    exact congrArg Neg.neg (real_inner_comm w ν)
  let P : Space →L[ℝ] R₂ := (a.repr.toContinuousLinearEquiv : planeAt θ →L[ℝ] R₂).comp
    (planeAt θ).orthogonalProjectionOnto
  have hP (y : Space) : P y = planeCoordinates a y := (planeCoordinates_eq a y).symm
  have hd : fderiv ℝ (fun y => C.inverse (0,y)) x = (T.momentum σ (0,x) θ).prod P := by
    have h₁ : HasFDerivAt (fun y : Space => T.v σ (0,y) θ) (T.momentum σ (0,x) θ) x :=
      (((T.slice_smooth (σ := σ) (p := (0,x)) (θ := θ) h0).differentiable (by simp) x).const_mul
        σ.val).hasFDerivAt
    refine ((h₁.prodMk P.hasFDerivAt).congr_of_eventuallyEq (.of_forall fun y => ?_)).fderiv
    exact (hC y).trans (Prod.ext rfl (hP y).symm)
  let D (i : Fin 2) : Space := spatialDeriv C.X (0,q) (0,std i)
  have hD (i : Fin 2) : (T.momentum σ (0,x) θ (D i),P (D i)) = ((0:ℝ),std i) := by
    have h₂ := C.inverse_deriv h0 q (0,std i)
    rwa [hq,hd] at h₂
  have hn (i : Fin 2) : ⟪-ν,D i⟫ = 0 := by
    rw [inner_neg_left,real_inner_comm,← hm]
    exact congrArg Prod.fst (hD i)
  have ha (i k : Fin 2) : ⟪(a i : Space),D k⟫ = if i = k then 1 else 0 := by
    have h₂ := congrArg (fun y : ℝ × R₂ => y.2 i) (hD k)
    rw [show (T.momentum σ (0,x) θ (D k),P (D k)).2 = planeCoordinates a (D k) from hP _] at h₂
    refine h₂.trans ?_
    simp
  let V := T.V σ (0,x) θ
  have hV : 0 < ⟪-ν,V⟫ := by
    rw [inner_neg_left,real_inner_comm,← hm]
    change 0 < T.momentum σ (0,x) θ (T.b σ (0,x) θ • T.raised σ (0,x) θ)
    rw [map_smul]
    exact mul_pos (T.b_pos h0) (T.raised_pos h0)
  have hs : planeSign G.toFramed ν (a 0) (a 1) * (originFrame G.toFramed).det ![V,D 0,D 1] =
      ⟪-ν,V⟫ := by
    rw [planeSign_mul]
    simp [Matrix.det_fin_three,hn,ha,-inner_neg_left]
  obtain ⟨r,hr,hvol⟩ := slabVolume_spatial G (z := (0,x)) h0
  have hc : C.capVolume (oriented G.toFramed) q =
      r * (originFrame G.toFramed).det ![V,D 0,D 1] := by
    rw [← hvol]
    change G.product.volume (oriented G.toFramed) (0,C.X (0,q)) _ = _
    rw [hq,T.phase_N h0]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> rfl
  have hw : 0 < C.capVolume (oriented G.toFramed) q ↔ 0 < planeSign G.toFramed ν (a 0) (a 1) := by
    rw [hc,mul_pos_iff_of_pos_left hr]
    constructor
    · exact fun h₂ => pos_of_mul_pos_left (hs ▸ hV) h₂.le
    · exact fun h₂ => pos_of_mul_pos_right (hs ▸ hV) h₂.le
  rw [← hw]
  refine ⟨fun hp => (C.positive_iff _).mp hp q,fun hp => ?_⟩
  rcases C.capVolume_sign (oriented G.toFramed) h with h₂ | h₂
  · exact h₂
  · exact absurd (h₂ q) (not_lt.mpr hp.le)

end Charts

end Curvature.Aggregation.PrefixData
