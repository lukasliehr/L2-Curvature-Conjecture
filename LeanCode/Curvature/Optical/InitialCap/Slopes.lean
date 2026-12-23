import Curvature.Initial.SelectedGraphs
import Curvature.Optical.InitialCap.Angular

/-!
# Slopes and areas of the cap sections

Shared by Lemmas `st:fd062-3:cap-defects` and `st:fd096-3:expansion`. A small defect of the
spatial differential of the phase bounds the slope of every section over the horizontal plane.
The physical area does not depend on the orthonormal horizontal axes, so it is the area of the
selected graph.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open Inversion (Seed)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

theorem plane_inner {w : Sphere} (z : planeAt w) : ⟪w.val,z.val⟫ = 0 := by
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right,← Angular.planeAt_eq]
  exact z.property

theorem sphere_inner (w : Sphere) : ⟪w.val,w.val⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere w,one_pow]

namespace Section
variable {u : Seed} {w : Sphere} {v : ℝ}

theorem X_fderiv (S : Section u w v) (y z : Plane) :
    fderiv ℝ S.X y z = (S.L z).val + fderiv ℝ S.f y z • w.val := by
  have hL : HasFDerivAt (fun y => (S.L y).val)
      ((planeAt w).subtypeL.comp S.L.toContinuousLinearEquiv.toContinuousLinearMap) y :=
    ((planeAt w).subtypeL.comp S.L.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt
  have hf := (S.smooth.differentiable (by simp) y).hasFDerivAt
  have hd := hL.add (hf.smul_const w.val)
  rw [show S.X = (fun y => (S.L y).val) + fun y => S.f y • w.val from funext S.X_eq,hd.fderiv]
  rfl

/-- The differential of the phase vanishes along the section. -/
theorem slope_identity (hu : ContMDiff (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ u)
    (S : Section u w v) (y z : Plane) :
    Dx u w (S.X y) (S.L z).val + fderiv ℝ S.f y z * Dx u w (S.X y) w.val = 0 := by
  have hp := ((phase_smooth hu w).differentiable (by simp) (S.X y)).hasFDerivAt
  have hx := (S.X_smooth.differentiable (by simp) y).hasFDerivAt
  have hc := hp.comp y hx
  have he : (fun x => u (x,w)) ∘ S.X = fun _ => v := funext S.X_level
  rw [he] at hc
  have hz := DFunLike.congr_fun (hc.unique (hasFDerivAt_const v y)) z
  rw [ContinuousLinearMap.comp_apply,S.X_fderiv,map_add,map_smul] at hz
  exact hz

/-- The slope of a section is at most four thirds of the defect of the differential. -/
theorem slope_le (hu : ContMDiff (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ u)
    (S : Section u w v) {δ : ℝ} (hd : δ ≤ 1/4)
    (hc : ∀ x, ‖Dx u w x - innerSL ℝ w.val‖ ≤ δ) (y : Plane) :
    ‖fderiv ℝ S.f y‖ ≤ 4/3*δ := by
  have h₀ : 0 ≤ δ := (norm_nonneg _).trans (hc 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have hi := S.slope_identity hu y z
  set P := Dx u w (S.X y)
  have hz := plane_inner (S.L z)
  have h₁ : |P (S.L z).val| ≤ δ * ‖z‖ := by
    have he : P (S.L z).val = (P - innerSL ℝ w.val) (S.L z).val := by
      rw [_root_.sub_apply,innerSL_apply_apply,hz,sub_zero]
    rw [he,← Real.norm_eq_abs]
    refine ((P - innerSL ℝ w.val).le_opNorm _).trans ?_
    rw [Submodule.norm_coe,S.L.norm_map]
    exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)
  have hw : ‖w.val‖ = 1 := norm_eq_of_mem_sphere w
  have h₂ : 3/4 ≤ P w.val := by
    have he : P w.val = (P - innerSL ℝ w.val) w.val + 1 := by
      rw [_root_.sub_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,hw]
      ring
    have hb := (abs_le.mp ((Real.norm_eq_abs _).symm.trans_le
      (((P - innerSL ℝ w.val).le_opNorm w.val).trans_eq (by rw [hw,mul_one])))).1
    linarith [hc (S.X y)]
  have h₃ : |fderiv ℝ S.f y z| * P w.val ≤ δ * ‖z‖ := by
    rw [← abs_of_nonneg (show 0 ≤ P w.val by linarith),← abs_mul]
    rw [show fderiv ℝ S.f y z * P w.val = -(P (S.L z).val) by linarith,abs_neg]
    exact h₁
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg (fderiv ℝ S.f y z)]

/-! ## Two choices of the horizontal axes -/

variable (S T : Section u w v)

/-- The change between two choices of horizontal axes. -/
def turn : Plane ≃ₗᵢ[ℝ] Plane := S.L.trans T.L.symm

theorem X_turn (y : Plane) : S.X y = T.X (S.turn T y) := by
  have hm : S.X y ∈ EntireGraph.P T.Q T.f := by
    rw [T.level]
    exact S.X_level y
  obtain ⟨z,hz⟩ := hm
  have he : T.X z = S.X y := hz
  rw [T.X_eq,S.X_eq] at he
  have hi := congrArg (fun q => ⟪w.val,q⟫) he
  simp only [inner_add_right,real_inner_smul_right,plane_inner,sphere_inner,zero_add,
    mul_one] at hi
  rw [hi] at he
  have hv : T.L z = S.L y := Subtype.ext (add_right_cancel he)
  have ht : S.turn T y = z := by
    change T.L.symm (S.L y) = z
    rw [← hv,T.L.symm_apply_apply]
  rw [ht]
  exact hz.symm

theorem gamma_turn (g : Field) (y a b : Plane) :
    form (S.gamma g y) a b = form (T.gamma g (S.turn T y)) (S.turn T a) (S.turn T b) := by
  have hd (c : Plane) : fderiv ℝ S.X y c = fderiv ℝ T.X (S.turn T y) (S.turn T c) := by
    have ht := (T.X_smooth.differentiable (by simp) (S.turn T y)).hasFDerivAt.comp y
      (S.turn T).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    rw [show S.X = T.X ∘ (S.turn T) from funext (S.X_turn T)]
    exact DFunLike.congr_fun ht.fderiv c
  have h₁ := EntireGraph.pullback S.smooth S.Q g y a b
  have h₂ := EntireGraph.pullback T.smooth T.Q g (S.turn T y) (S.turn T a) (S.turn T b)
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  change form (g (S.X y)) (fderiv ℝ S.X y a) (fderiv ℝ S.X y b) =
    form (g (T.X (S.turn T y))) (fderiv ℝ T.X (S.turn T y) (S.turn T a))
      (fderiv ℝ T.X (S.turn T y) (S.turn T b))
  rw [hd,hd,S.X_turn T]

theorem det_turn (g : Field) (y : Plane) :
    (S.gamma g y).det = (T.gamma g (S.turn T y)).det := by
  let R : Mat 2 := fun i j => S.turn T (axis j) i
  have hR (j : Fin 2) : S.turn T (axis j) = ∑ i, R i j • axis i :=
    (Sobolev.sum_coord_axis _).symm
  have ho : Rᵀ * R = 1 := by
    ext i j
    have hi : ⟪S.turn T (axis i),S.turn T (axis j)⟫ = ⟪axis i,axis j⟫ :=
      (S.turn T).inner_map_map _ _
    rw [PiLp.inner_apply] at hi
    have he : ⟪(axis i : Plane),axis j⟫ = (1 : Mat 2) i j := by
      have hb := (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_ite i j
      rw [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply] at hb
      exact hb.trans (Matrix.one_apply).symm
    rw [he] at hi
    rw [Matrix.mul_apply,← hi]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hg : S.gamma g y = Rᵀ * T.gamma g (S.turn T y) * R := by
    ext i j
    rw [← RicciCoordinates.form_axis (S.gamma g y) i j,S.gamma_turn T]
    change form _ (S.turn T (axis i)) (S.turn T (axis j)) = _
    rw [hR i,hR j]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,
      Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hf : form (T.gamma g (S.turn T y)) (axis l) (axis k) = T.gamma g (S.turn T y) l k :=
      RicciCoordinates.form_axis _ l k
    rw [hf]
    ring
  have hr : R.det * R.det = 1 := by
    have h := congrArg Matrix.det ho
    rwa [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
  rw [hg,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  linear_combination (T.gamma g (S.turn T y)).det * hr

/-- The metric area of a level does not depend on the horizontal axes. -/
theorem area_unique (g : Field) (hg : ContDiff ℝ ∞ g) : S.area g = T.area g := by
  have hr (R : Section u w v) : Measurable fun y => ENNReal.ofReal √(R.gamma g y).det := by
    have hc : Continuous fun y => R.gamma g y := by
      refine continuous_matrix fun i j => ?_
      have he : (fun y => R.gamma g y i j) =
          fun y => form (g (R.X y)) (R.Z i y) (R.Z j y) := funext fun y => R.gamma_apply g y i j
      rw [he]
      have hz (k : Fin 2) : Continuous (R.Z k) :=
        (R.X_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
      have hf : Continuous fun y => form (g (R.X y)) :=
        (contDiffOn_univ.mp (RicciCoordinates.field_regular hg.contDiffOn)).continuous.comp
          R.X_smooth.continuous
      exact (hf.clm_apply (hz i)).clm_apply (hz j)
    exact (hc.matrix_det.sqrt).measurable.ennreal_ofReal
  have hm := (S.turn T).toHomeomorph.toMeasurableEquiv
  have hp : MeasurePreserving (S.turn T) (volume : Measure Plane) volume :=
    (S.turn T).measurePreserving
  have hx : S.X = T.X ∘ S.turn T := funext (S.X_turn T)
  change (volume.withDensity fun y => ENNReal.ofReal √(S.gamma g y).det).map S.X =
    (volume.withDensity fun y => ENNReal.ofReal √(T.gamma g y).det).map T.X
  rw [hx,← Measure.map_map T.X_smooth.continuous.measurable hp.measurable]
  congr 1
  have hs : (fun y => ENNReal.ofReal √(S.gamma g y).det) =
      (fun y => ENNReal.ofReal √(T.gamma g y).det) ∘ S.turn T :=
    funext fun y => by rw [Function.comp_apply,S.det_turn T]
  rw [hs]
  refine Measure.ext fun K hK => ?_
  rw [Measure.map_apply hp.measurable hK,withDensity_apply _ (hp.measurable hK),
    withDensity_apply _ hK,← hp.setLIntegral_comp_preimage hK (hr T)]
  rfl

end Section
end Curvature.Optical.InitialCap
