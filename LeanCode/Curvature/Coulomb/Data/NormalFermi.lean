import Curvature.Coulomb.Data.AccelerationSource
import Curvature.Coulomb.Data.Buffer
import Curvature.Coulomb.Data.SlabCalculus
import Curvature.Geometry.Temporal.Density

/-!
# The Fermi equation in normal coordinates

Lemma `st:fd042-1:normal-fermi`. On a normal product `ġ = -2nk` and `dn = n g(a,·)` hold at every
point, also at the time faces. For `Bⁱⱼ = n gⁱᵖ k_pj` a spatial field satisfies
`D_T V = n⁻¹(V̇ - BV) + g(a,V)T`, which gives the ordinary differential equation `V̇ = BV`. For
maximal leaves the volume density is constant in time.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Observer (OrthoFrame)
open Sequence.Bundle (frame frame_ortho)
open CoordinateDensity (matrix density matrix_apply)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ, X)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

theorem sum_axis (v : X) : ∑ i, v i • (axis i : X) = v := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] at h
  exact h

/-- The matrix `(Lⁱⱼ)` of an endomorphism, `L e_j = Lⁱⱼ e_i`. -/
def endomorphismArray (L : X →L[ℝ] X) : Mat₃ := Matrix.of fun i j => (L (axis j)) i

/-- The length of a field of endomorphisms of the tangent spaces. -/
def endomorphismLength {g : BilinearField I X} (hg : IsRiemannian I g)
    (L : ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x) (x : X) : ℝ :=
  √(∑ j, g x (L x (frame hg x j)) (L x (frame hg x j)))

namespace Leaf

variable {J : Time.Domain} (P : SlabMetric J) (r : J) (x : X)

theorem slab_mem : ((r.val,x) : Event) ∈ P.slab := ⟨r.property,mem_univ _⟩

theorem shape_coordinates (q : J × X) (w : TangentSpace A q) :
    dι q (shape P q w) = P.cov P.T (incl q) (dι q w) :=
  P.connection (Y := T P) P.T_slab P.normal_eq q w

/-- `k = -(2n)⁻¹∂_t g`, one sided at the time faces. -/
theorem second_eq (u v : X) : second P r x u v =
    -(1/2 * (P.n (r.val,x))⁻¹ * P.dh (r.val,x) (1,0) u v) := by
  have h := P.shape_pair (slab_mem P r x) (0,u) v
  have hu : dι (slice r x) (mfderiv I A (slice r) x u) = (0,u) := slice_deriv r x u
  have hv : dι (slice r x) (mfderiv I A (slice r) x v) = (0,v) := slice_deriv r x v
  change -(P.metric (r.val,x) (dι (slice r x) (shape P (slice r x) (mfderiv I A (slice r) x u)))
    (dι (slice r x) (mfderiv I A (slice r) x v))) = _
  rw [shape_coordinates,hu,hv]
  refine congrArg Neg.neg (h.trans ?_)
  simp only [mul_zero,add_zero]

theorem dh_symm {p : Event} (hp : p ∈ P.slab) (U : Event) (u v : X) :
    P.dh p U u v = P.dh p U v u := by
  have hh := (SlabMetric.slab_differentiable P.smooth_h hp).hasFDerivWithinAt
  have h (u v : X) := (hh.clm_apply (hasFDerivWithinAt_const u p _)).clm_apply
    (hasFDerivWithinAt_const v p _)
  have he := DFunLike.congr_fun ((P.unique p hp).eq
    ((h u v).congr (fun q hq => P.h_symm hq v u) (P.h_symm hp v u)) (h v u)) U
  simp only [_root_.add_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.comp_apply,
    _root_.zero_apply,map_zero,zero_add] at he
  exact he

theorem second_symm (u v : X) : second P r x u v = second P r x v u := by
  rw [second_eq,second_eq,dh_symm P (slab_mem P r x)]

/-- `∂_t g = -2nk`. -/
theorem metric_time : HasDerivWithinAt (fun s : ℝ => P.h (s,x))
    (-(2 * P.n (r.val,x)) • (second P r x : Chart.Form X)) J.carrier r.val := by
  have h := SlabMetric.time_derivative P.smooth_h (slab_mem P r x)
  refine h.congr_deriv ?_
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  have hn := (P.n_pos (slab_mem P r x)).ne'
  have hs := second_eq P r x u v
  change P.dh (r.val,x) (1,0) u v = -(2 * P.n (r.val,x)) * second P r x u v
  rw [hs]
  field_simp

theorem metric_entry (u v : X) : HasDerivWithinAt (fun s : ℝ => P.h (s,x) u v)
    (-(2 * P.n (r.val,x)) * second P r x u v) J.carrier r.val := by
  have h := ((metric_time P r x).clm_apply (hasDerivWithinAt_const r.val _ u)).clm_apply
    (hasDerivWithinAt_const r.val _ v)
  refine h.congr_deriv ?_
  simp only [map_zero,add_zero]
  rfl

/-- `dn = n g(a,·)` on the leaves. -/
theorem lapse_space (u : X) : fderiv ℝ (fun y : X => P.n (r.val,y)) x u =
    P.n (r.val,x) * metric P r x (acceleration P r x) u := by
  have hn := (P.n_pos (slab_mem P r x)).ne'
  have h := P.shape_pair (slab_mem P r x) (P.T (r.val,x)) u
  have ha : metric P r x (acceleration P r x) u =
      P.metric (r.val,x) (P.cov P.T (r.val,x) (P.T (r.val,x))) (0,u) := by
    have hT : dι (slice r x) (T P (slice r x)) = P.T (r.val,x) := P.normal_eq (slice r x)
    rw [P.metric_apply,← hT]
    change _ = _ + P.h (r.val,x) (P.cov P.T (incl (slice r x)) (dι (slice r x) _)).2 u
    rw [← shape_coordinates]
    simp only [mul_zero,zero_add]
    rfl
  rw [ha,h,SlabMetric.space_derivative P.smooth_n (slab_mem P r x)]
  change P.dn (r.val,x) (0,u) = _
  simp only [SlabMetric.T,map_zero,_root_.zero_apply,mul_zero,zero_add]
  field_simp

/-- The spatial endomorphism `Bⁱⱼ = n gⁱᵖ k_pj`. -/
def B : X →L[ℝ] X :=
  P.n (r.val,x) • (P.h (r.val,x)).inverse.comp (second P r x : X →L[ℝ] X →L[ℝ] ℝ)

theorem metric_invertible : (P.h (r.val,x)).IsInvertible :=
  (CoordinateDensity.metric_on (riemannian P r)).invertible x (mem_univ x)

theorem B_pair (u v : X) : P.h (r.val,x) (B P r x u) v = P.n (r.val,x) * second P r x u v := by
  change P.h (r.val,x) (P.n (r.val,x) • (P.h (r.val,x)).inverse (second P r x u)) v = _
  rw [map_smul,(metric_invertible P r x).self_apply_inverse]
  rfl

theorem array_det : 0 < (array P r.val x).det :=
  gram_det_positive (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (metric P r x).toBilinForm
    ((riemannian P r).symm x) ((riemannian P r).positive x)

theorem secondArray_apply (i j : Fin 3) :
    secondArray P r.val x i j = second P r x (axis i) (axis j) := by
  rw [secondArray_eq]
  rfl

/-- The coordinate matrix of B is `n g⁻¹ k`. -/
theorem B_matrix : endomorphismArray (B P r x) =
    P.n (r.val,x) • ((array P r.val x)⁻¹ * secondArray P r.val x) := by
  have h : array P r.val x * endomorphismArray (B P r x) =
      P.n (r.val,x) • secondArray P r.val x := by
    ext l j
    have hb := B_pair P r x (axis j) (axis l)
    rw [P.h_symm (slab_mem P r x)] at hb
    rw [Matrix.smul_apply,secondArray_apply,second_symm,smul_eq_mul,← hb,Matrix.mul_apply]
    conv_rhs => rw [← sum_axis (B P r x (axis j)),map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    exact congrArg (_ * ·) (matrix_apply _ _ _ _)
  rw [← Matrix.mul_smul,← h,Matrix.nonsing_inv_mul_cancel_left _ _ (array_det P r x).ne'.isUnit]

/-- `|B| = n|k|` in the metric `g(r)`. -/
theorem B_length : endomorphismLength (riemannian P r) (B P r) x =
    P.n (r.val,x) * length (riemannian P r) (k P r) x := by
  have hb := frame_ortho (riemannian P r) x
  have hn := (P.n_pos (slab_mem P r x)).le
  rw [endomorphismLength,← Real.sqrt_sq (mul_nonneg hn (length_nonneg (riemannian P r) _ x)),
    mul_pow,length,Sequence.Bundle.length_sq (riemannian P r) hb,DivCurl.sum_tuples_succ,
    Finset.mul_sum]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => ?_)
  rw [square_frame hb,Finset.mul_sum,← (Equiv.funUnique (Fin 1) _).symm.sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Real.norm_eq_abs,sq_abs,← mul_pow]
  exact congrArg (· ^ 2) (B_pair P r x _ _)

section Field

variable {V : Event → X} {Y : ∀ q : J × X, TangentSpace A q}

theorem time_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Event → F}
    (hf : Slab.Smooth J.carrier f) : derivWithin (fun s : ℝ => f (s,x)) J.carrier r.val =
      fderivWithin ℝ f P.slab (r.val,x) (1,0) := by
  obtain ⟨a,ha,b,hb,h⟩ := J.proper
  exact (SlabMetric.time_derivative hf (slab_mem P r x)).derivWithin
    (Time.uniqueDiff J.connected ⟨a,ha,b,hb,h.ne⟩ _ r.property)

/-- `D_T V = n⁻¹(V̇ - BV) + g(a,V)T` for a spatial field V. -/
theorem derivative_T (hV : Slab.Smooth J.carrier V) (hY : ∀ q, dι q (Y q) = (0,V (incl q))) :
    dι (slice r x) (P.lorentzian.toSmoothMetric.vectorDerivative Y (slice r x)
        (T P (slice r x))) =
      (0,(P.n (r.val,x))⁻¹ • (derivWithin (fun s : ℝ => V (s,x)) J.carrier r.val -
        B P r x (V (r.val,x)))) +
      metric P r x (acceleration P r x) (V (r.val,x)) • P.T (r.val,x) := by
  have hp := slab_mem P r x
  have hn := (P.n_pos hp).ne'
  have hs : Slab.Smooth J.carrier fun q : Event => ((0:ℝ),V q) := fun z hz =>
    (hV z hz).postcomp (a := fun v : X => ((0:ℝ),v)) hz isOpen_univ (mem_univ _)
      (contDiff_const.prodMk contDiff_id).contDiffOn
  have hT : dι (slice r x) (T P (slice r x)) = P.T (r.val,x) := P.normal_eq (slice r x)
  rw [P.connection hs hY,hT,time_deriv P r x hV]
  change P.cov _ (r.val,x) _ = _
  apply (P.metric_invertible hp).injective
  refine ContinuousLinearMap.ext fun w => ?_
  have hl := lapse_space P r x (V (r.val,x))
  rw [SlabMetric.space_derivative P.smooth_n hp] at hl
  change P.dn (r.val,x) (0,V (r.val,x)) = _ at hl
  have hk := second_eq P r x (V (r.val,x)) w.2
  rw [P.field_pair hp hV,map_add,map_smul,_root_.add_apply,_root_.smul_apply,P.T_pair hp,
    P.metric_apply,hl]
  simp only [map_smul,map_sub,_root_.smul_apply,_root_.sub_apply,smul_eq_mul,mul_zero,zero_mul,
    zero_add,B_pair,hk]
  field_simp
  ring

/-- A spatial field satisfies the Fermi equation at a point exactly when its coefficients satisfy
`V̇ = BV` there. -/
theorem fermi_iff (hV : Slab.Smooth J.carrier V) (hY : ∀ q, dι q (Y q) = (0,V (incl q))) :
    P.lorentzian.toSmoothMetric.vectorDerivative Y (slice r x) (T P (slice r x)) =
        metric P r x (acceleration P r x) (V (r.val,x)) • T P (slice r x) ↔
      derivWithin (fun s : ℝ => V (s,x)) J.carrier r.val = B P r x (V (r.val,x)) := by
  have hn := (P.n_pos (slab_mem P r x)).ne'
  have hT : dι (slice r x) (T P (slice r x)) = P.T (r.val,x) := P.normal_eq (slice r x)
  rw [← (incl_invertible (slice r x)).injective.eq_iff,map_smul,hT,derivative_T P r x hV hY,
    add_eq_right,Prod.ext_iff,← sub_eq_zero (b := B P r x _)]
  simp only [Prod.fst_zero,Prod.snd_zero,true_and,smul_eq_zero,inv_eq_zero,hn,false_or]

/-- The coefficient of T is `𝐠(D_T T,V)`. -/
theorem acceleration_pair (hY : ∀ q, dι q (Y q) = (0,V (incl q))) :
    P.field (slice r x) (shape P (slice r x) (T P (slice r x))) (Y (slice r x)) =
      metric P r x (acceleration P r x) (V (r.val,x)) := by
  rw [SlabMetric.field_apply,hY,P.metric_apply]
  change _ + P.h (r.val,x) (dι (slice r x) (shape P (slice r x) _)).2 (V (r.val,x)) = _
  simp only [mul_zero,zero_add]
  rfl

end Field
end Leaf

namespace BufferData

variable {s b c l C_S H t : ℝ} (B : BufferData s b c l C_S H)

theorem density_time (ht : t ∈ Icc s b) (x : X) :
    HasDerivWithinAt (fun u => √(Leaf.array B.space u x).det) 0 (Icc s b) t := by
  let r := B.time ht
  have hd : ∀ i j, HasDerivWithinAt (fun u => Leaf.array B.space u x i j)
      (-2 * B.space.n (t,x) * Leaf.secondArray B.space t x i j) (Icc s b) t := fun i j => by
    have h := (Leaf.metric_entry B.space r x (axis i) (axis j)).mono B.subset
    refine (h.congr (fun u _ => matrix_apply _ _ _ _) (matrix_apply _ _ _ _)).congr_deriv ?_
    have hk := Leaf.secondArray_apply B.space r x i j
    change _ = _ * Leaf.secondArray B.space r.val x i j
    rw [hk]
    change -(2 * B.space.n (t,x)) * _ = _
    ring
  refine (Temporal.density_derivative_within ht (Leaf.array_det B.space r x) hd).congr_deriv ?_
  have hm := B.maximal t ht x
  rw [traceForm_refl] at hm
  have hz : ((Leaf.array B.space t x)⁻¹ * Leaf.secondArray B.space t x).trace = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hm
    rw [Matrix.diag_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (congrArg (_ * ·) ((Leaf.secondArray_apply B.space r x j i).trans
      (Leaf.second_symm B.space r x _ _))).trans ?_
    rw [entry_refl]
    rfl
  rw [hz,mul_zero,zero_mul]

/-- The volume density is constant in time. -/
theorem density_constant (ht : t ∈ Icc s b) (x : X) :
    density (Leaf.metric B.space (B.time ht)) x =
      density (Leaf.metric B.space (B.time (left_mem_Icc.mpr B.le))) x := by
  rcases B.le.eq_or_lt with hs | hs
  · subst hs
    obtain rfl : t = s := le_antisymm ht.2 ht.1
    rfl
  · exact constant_of_has_deriv_right_zero (f := fun u => √(Leaf.array B.space u x).det)
      (fun u hu => (B.density_time hu x).continuousWithinAt)
      (fun u hu => (B.density_time (Ico_subset_Icc_self hu) x).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu)) t ht

/-- The leaf volume is `√(det g(s)) dx` on all leaves. -/
theorem volume_eq (ht : t ∈ Icc s b) : volumeMeasure (Leaf.riemannian B.space (B.time ht)) =
    volume.withDensity fun x => ENNReal.ofReal
      (density (Leaf.metric B.space (B.time (left_mem_Icc.mpr B.le))) x) := by
  rw [volume_density]
  simp only [B.density_constant ht]

end BufferData
end Curvature.Coulomb
