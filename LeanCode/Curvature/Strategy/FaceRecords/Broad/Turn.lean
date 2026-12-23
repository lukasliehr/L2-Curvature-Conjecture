import Curvature.Optical.FixedFace.Data
import Curvature.Optical.NormalizedPhase.CutCharts.Coordinates

/-!
# The change of the round basis in the angular labels

For `st:fd152-2:angular`. Two round bases at the same angle give plane labels which differ by a
linear isometry. The square sum of the first derivatives of the section metric and its norm in
plane Lebesgue measure do not depend on the basis.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open Angular (Sphere planeAt)
open Chart (Form)
open NormalizedPhase (AngularBasis join join_succ join_zero label label_fst labelIso labelIso_apply
  labelIso_succ)
open Sobolev (axis)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

namespace FixedFace

section Labels
variable {θ : Sphere} (b b' : AngularBasis θ)

/-- The isometry from the plane labels in the basis `b` to the plane labels in the basis `b'`. -/
def turn : R₂ ≃ₗᵢ[ℝ] R₂ := b.repr.symm.trans b'.repr

theorem turn_apply (y : R₂) (i : Fin 2) : turn b b' y i = ∑ j, y j * ⟪b' i,b j⟫ := by
  change b'.repr (b.repr.symm y) i = _
  rw [b'.repr_apply_apply,← b.sum_repr_symm,inner_sum]
  exact Finset.sum_congr rfl fun j _ => real_inner_smul_right _ _ _

theorem label_snd (q : ℝ × R₂) (i : Fin 2) : (label b q).snd (b i) = q.2 i := by
  rw [← labelIso_succ b,← join_succ]
  exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i.succ)
    ((labelIso b).apply_symm_apply (join q))

theorem label_turn (q : ℝ × R₂) : label b q = label b' (q.1,turn b b' q.2) := by
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ (ContinuousLinearMap.ext fun w => ?_))
  · exact (label_fst b q).trans (label_fst b' (q.1,turn b b' q.2)).symm
  · have h (i : Fin 2) : (label b q).snd (b' i) = (label b' (q.1,turn b b' q.2)).snd (b' i) := by
      rw [label_snd,turn_apply]
      conv_lhs => rw [← b.sum_repr (b' i),map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,label_snd,b.repr_apply_apply,smul_eq_mul,mul_comm,real_inner_comm]
    change (label b q).snd w = (label b' (q.1,turn b b' q.2)).snd w
    rw [← b'.sum_repr w,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,h i]

end Labels

section Squares

/-- The square sum of a functional over an orthonormal basis is the square of its norm. -/
theorem square_sum (e : OrthonormalBasis (Fin 2) ℝ R₂) (f : R₂ →L[ℝ] ℝ) :
    ∑ i, f (e i) ^ 2 = ‖f‖ ^ 2 := by
  let a := (InnerProductSpace.toDual ℝ R₂).symm f
  have ha (v : R₂) : ⟪a,v⟫ = f v := InnerProductSpace.toDual_symm_apply
  have hn : ‖a‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ _
  have hs := e.sum_sq_norm_inner_left a
  simp only [ha,hn,Real.norm_eq_abs,sq_abs] at hs
  exact hs

theorem square_turn (O : R₂ ≃ₗᵢ[ℝ] R₂) (f : R₂ →L[ℝ] ℝ) :
    ∑ i, f (O (axis i)) ^ 2 = ∑ i, f (axis i) ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have he (i : Fin 2) : e i = axis i := EuclideanSpace.basisFun_apply (Fin 2) ℝ i
  have h := (square_sum (e.map O) f).trans (square_sum e f).symm
  simpa only [OrthonormalBasis.map_apply,he] using h

/-- The square sum of the components of a trilinear form is invariant under isometries. -/
theorem cube_turn (O : R₂ ≃ₗᵢ[ℝ] R₂) (F : R₂ →L[ℝ] R₂ →L[ℝ] R₂ →L[ℝ] ℝ) :
    ∑ i, ∑ a, ∑ c, F (O (axis i)) (O (axis a)) (O (axis c)) ^ 2 =
      ∑ i, ∑ a, ∑ c, F (axis i) (axis a) (axis c) ^ 2 := by
  have h₁ (G : R₂ →L[ℝ] R₂ →L[ℝ] ℝ) : ∑ a, ∑ c, G (O (axis a)) (O (axis c)) ^ 2 =
      ∑ a, ∑ c, G (axis a) (axis c) ^ 2 := by
    calc _ = ∑ a, ∑ c, G (O (axis a)) (axis c) ^ 2 :=
          Finset.sum_congr rfl fun a _ => square_turn O (G (O (axis a)))
      _ = ∑ c, ∑ a, G.flip (axis c) (O (axis a)) ^ 2 := Finset.sum_comm
      _ = ∑ c, ∑ a, G.flip (axis c) (axis a) ^ 2 :=
          Finset.sum_congr rfl fun c _ => square_turn O (G.flip (axis c))
      _ = _ := Finset.sum_comm
  calc _ = ∑ i, ∑ a, ∑ c, F (O (axis i)) (axis a) (axis c) ^ 2 :=
        Finset.sum_congr rfl fun i _ => h₁ (F (O (axis i)))
    _ = ∑ a, ∑ i, ∑ c, F (O (axis i)) (axis a) (axis c) ^ 2 := Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ i, F (O (axis i)) (axis a) (axis c) ^ 2 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ i, F (axis i) (axis a) (axis c) ^ 2 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
          square_turn O (((ContinuousLinearMap.apply ℝ ℝ (axis c)).comp
            (ContinuousLinearMap.apply ℝ (R₂ →L[ℝ] ℝ) (axis a))).comp F)
    _ = ∑ a, ∑ i, ∑ c, F (axis i) (axis a) (axis c) ^ 2 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end Squares

section Metric
variable {S Λ Λ' η η' K K' : ℝ} {B : Lapse.Data S Λ η} {B' : Lapse.Data S Λ' η'}
    (C : Charts B K) (C' : Charts B' K') (O : R₂ ≃ₗᵢ[ℝ] R₂)

theorem Charts.gamma_initial (hS : 0 < S) (v : ℝ) : ContDiff ℝ ∞ fun x => C.gamma v (0,x) := by
  have hs : S ∈ Ioc 0 S := ⟨hS,le_rfl⟩
  have hm : (fun x => C.gamma v (0,x)) = ((C.plane v hs).P 0).g :=
    (funext fun x => C.sections_eq v hs (left_mem_Icc.mpr hS.le) x).symm
  rw [hm]
  exact ((C.plane v hs).P 0).smooth

/-- The section metrics at time zero of two charts which differ by an isometry of the labels. -/
theorem gamma_turn (hg : B.g = B'.g) (h : ∀ q, C.Φ 0 q = C'.Φ 0 (q.1,O q.2)) (v : ℝ)
    (y w w' : R₂) : C.gamma v (0,y) w w' = C'.gamma v (0,O y) (O w) (O w') := by
  have hd (u : R₂) : fderiv ℝ (C.Φ 0) (v,y) (0,u) = fderiv ℝ (C'.Φ 0) (v,O y) (0,O u) := by
    let A : (ℝ × R₂) →L[ℝ] ℝ × R₂ := (ContinuousLinearMap.fst ℝ ℝ R₂).prod
      ((O.toContinuousLinearEquiv : R₂ →L[ℝ] R₂).comp (ContinuousLinearMap.snd ℝ ℝ R₂))
    have hA : (C.Φ 0 : ℝ × R₂ → Angular.Space) = (C'.Φ 0 : ℝ × R₂ → Angular.Space) ∘ A := funext h
    have hf := ((C'.Φ 0).contMDiff.contDiff.differentiable (by simp) (A (v,y))).hasFDerivAt.comp
      (v,y) A.hasFDerivAt
    rw [hA,hf.fderiv]
    rfl
  have hp : C.faceIn v (0,y) = C'.faceIn v (0,O y) := Prod.ext rfl (h (v,y))
  rw [Charts.gamma_apply,Charts.gamma_apply,hd,hd,hp,hg]

/-- The norm of the derivatives of the section metric at time zero is the same in all round
bases. -/
theorem initialGradient_turn (hS : 0 < S) (hg : B.g = B'.g)
    (h : ∀ q, C.Φ 0 q = C'.Φ 0 (q.1,O q.2)) (v : ℝ) :
    eLpNorm (C.initialGradient v) 2 volume = eLpNorm (C'.initialGradient v) 2 volume := by
  have hd (y : R₂) (i a c : Fin 2) :
      fderiv ℝ (fun x => C.gamma v (0,x)) y (axis i) (axis a) (axis c) =
        fderiv ℝ (fun x => C'.gamma v (0,x)) (O y) (O (axis i)) (O (axis a)) (O (axis c)) := by
    let L : R₂ →L[ℝ] R₂ := (O.toContinuousLinearEquiv : R₂ →L[ℝ] R₂)
    let A (w w' : R₂) : Form R₂ →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ w').comp (ContinuousLinearMap.apply ℝ (R₂ →L[ℝ] ℝ) w)
    have h₁ := (A (axis a) (axis c)).hasFDerivAt.comp y
      ((C.gamma_initial hS v).differentiable (by simp) y).hasFDerivAt
    have h₂ := (A (O (axis a)) (O (axis c))).hasFDerivAt.comp y
      (((C'.gamma_initial hS v).differentiable (by simp) (L y)).hasFDerivAt.comp y L.hasFDerivAt)
    have he : (A (axis a) (axis c) ∘ fun x => C.gamma v (0,x)) =
        A (O (axis a)) (O (axis c)) ∘ (fun x => C'.gamma v (0,x)) ∘ L :=
      funext fun x => gamma_turn C C' O hg h v x (axis a) (axis c)
    rw [he] at h₁
    exact congrArg (fun G : R₂ →L[ℝ] ℝ => G (axis i)) (h₁.unique h₂)
  have he : C.initialGradient v = C'.initialGradient v ∘ O := funext fun y => by
    simp only [Charts.initialGradient,Function.comp_apply,hd]
    rw [cube_turn O]
  rw [he]
  have hO := O.toHomeomorph.measurableEmbedding
  have hv : Measure.map O volume = volume := O.measurePreserving.map_eq
  conv_rhs => rw [← hv]
  exact (hO.eLpNorm_map_measure).symm

end Metric

end FixedFace

end Curvature.Optical
