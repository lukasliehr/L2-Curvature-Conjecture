import Curvature.Optical.InitialCap.Comparison
import Curvature.Optical.InitialCap.Expansion.Family
import Curvature.Optical.InitialCap.Expansion.Identities

/-!
# The planes of a family of cap sections

For step 1 of Lemma `st:fd096-3:expansion`. The tangent map of the graph and the induced metric
are uniform coefficients with half order derivatives. The induced metrics are comparable with the
flat one with constant `2` and their distance from it is linear in the size.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field)
open Sobolev (axis)
open Heat.Plane (Comparable Mat)
open Sharp (X)
open Bootstrap (Root.matrix Root.frame Root.coordinate Root.initial)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The matrix of a form on the standard axes. -/
def formMatrix : Chart.Form X →L[ℝ] Mat := LinearMap.toContinuousLinearMap {
  toFun T := Matrix.of fun i j => T (axis i) (axis j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl }

theorem formMatrix_apply (T : Chart.Form X) (i j : Fin 2) :
    formMatrix T i j = T (axis i) (axis j) := rfl

theorem matrix_norm_sum (A : Mat) {b : ℝ} (h : ∀ i j, |A i j| ≤ b) : ‖A‖ ≤ 4*b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (h 0 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  have hs : ‖A‖^2 = ∑ i, ∑ j, A i j^2 := by
    rw [Matrix.frobenius_norm_def]
    rw [← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [Real.rpow_two,Real.norm_eq_abs,sq_abs]
  have he (i j : Fin 2) : A i j^2 ≤ b^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  rw [hs]
  calc
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, b^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      nlinarith [sq_nonneg b]

namespace Family
variable {ι : Type*} (F : Family ι)

theorem tame_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ι → E}
    (h : ∃ K : ℝ, ∀ i, ‖v i‖ ≤ K) : Tame F.η (fun i (_ : X) => v i) :=
  ⟨Coef.const h,Half.zero.congr fun i y => by rw [fderiv_fun_const,Pi.zero_apply]⟩

theorem tame_N : Tame F.η (fun i y => (F.C i).N (F.w i) (F.Y i y)) :=
  F.tame_of_gradient F.normal_smooth ⟨2,F.normal_bound⟩ F.half_dN

theorem tame_G : Tame F.η (fun i y => field (F.C i).g (F.Y i y)) :=
  F.tame_of_gradient (a := fun i => field (F.C i).g)
    (fun i => (matrixForm 3).contDiff.comp (F.C i).metric.smooth) ⟨2,F.metric_bound⟩ F.half_dG

theorem tame_flat : Tame F.η
    (fun i y => field (F.C i).g (F.Y i y) ((F.C i).N (F.w i) (F.Y i y))) :=
  Tame.bilin (ContinuousLinearMap.id ℝ (Chart.Form Ambient)) F.tame_G F.tame_N

theorem tame_w : Tame F.η (fun i (_ : X) => (F.w i).val) :=
  F.tame_const ⟨1,fun i => (norm_eq_of_mem_sphere (F.w i)).le⟩

theorem tame_lead : Tame F.η F.lead :=
  Tame.bilin (ContinuousLinearMap.id ℝ (Ambient →L[ℝ] ℝ)) F.tame_flat F.tame_w

theorem tame_lead_inv : Tame F.η (fun i y => (F.lead i y)⁻¹) :=
  Tame.comp_closed (Φ := fun t : ℝ => t⁻¹) (K := Iic (-1/2)) (U := {0}ᶜ) isClosed_Iic
    isOpen_compl_singleton (fun t ht h0 => by
      rw [mem_singleton_iff.mp h0] at ht
      norm_num [mem_Iic] at ht) (contDiffOn_inv ℝ) F.tame_lead F.lead_le

theorem tame_height : Tame F.η (fun i y => fderiv ℝ (F.S i).f y) := by
  have hc := Tame.bilin (ContinuousLinearMap.compL ℝ X Ambient ℝ) F.tame_flat
    (F.tame_const (v := F.flat) ⟨1,fun i => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun z => by rw [flat_apply,Submodule.norm_coe,(F.S i).L.norm_map,one_mul]⟩)
  have h := (Tame.bilin (ContinuousLinearMap.lsmul ℝ ℝ) F.tame_lead_inv hc).clm
    (-ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ))
  have he : (fun i y => fderiv ℝ (F.S i).f y) = fun i y =>
      (-ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ)) (ContinuousLinearMap.lsmul ℝ ℝ (F.lead i y)⁻¹
        (ContinuousLinearMap.compL ℝ X Ambient ℝ (field (F.C i).g (F.Y i y)
          ((F.C i).N (F.w i) (F.Y i y))) (F.flat i))) :=
    funext fun i => funext fun y => F.height_eq i y
  rw [he]
  exact h

theorem Tame.add' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {η : ι → ℝ} {a b : ι → X → E} (ha : Tame η a) (hb : Tame η b) :
    Tame η (fun i y => a i y + b i y) :=
  (ha.prodMk hb).clm (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

/-- The tangent map of the graph has a half order derivative. -/
theorem tame_T : Tame F.η (fun i y => fderiv ℝ (F.Y i) y) := by
  have h := Tame.add' (F.tame_const (v := F.flat) ⟨1,fun i =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun z => by rw [flat_apply,Submodule.norm_coe,(F.S i).L.norm_map,one_mul]⟩)
    (Tame.bilin (ContinuousLinearMap.smulRightL ℝ X Ambient) F.tame_height F.tame_w)
  have he : (fun i y => fderiv ℝ (F.Y i) y) = fun i y => F.flat i +
      ContinuousLinearMap.smulRightL ℝ X Ambient (fderiv ℝ (F.S i).f y) (F.w i).val :=
    funext fun i => funext fun y => F.tangent_eq i y
  rw [he]
  exact h

/-! ## The induced metric -/

/-- The induced form in graph coordinates. -/
def planeForm (i : ι) (y : X) : Chart.Form X :=
  pull (field (F.C i).g (F.Y i y)) (fderiv ℝ (F.Y i) y)

theorem tame_plane : Tame F.η F.planeForm := by
  have h₁ := Tame.bilin (E := Ambient →L[ℝ] Ambient →L[ℝ] ℝ) (F := X →L[ℝ] Ambient)
    (G := X →L[ℝ] Ambient →L[ℝ] ℝ)
    (ContinuousLinearMap.compL ℝ X Ambient (Ambient →L[ℝ] ℝ)) F.tame_G F.tame_T
  have h₂ := Tame.clm (F := (Ambient →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ) F.tame_T
    (ContinuousLinearMap.compL ℝ X Ambient ℝ).flip
  exact Tame.bilin (E := (Ambient →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ) (F := X →L[ℝ] Ambient →L[ℝ] ℝ)
    (G := X →L[ℝ] X →L[ℝ] ℝ)
    (ContinuousLinearMap.compL ℝ X (Ambient →L[ℝ] ℝ) (X →L[ℝ] ℝ)) h₂ h₁

theorem tangent_norm (i : ι) (y z : X) :
    ‖fderiv ℝ (F.Y i) y z‖^2 = ‖z‖^2 + (fderiv ℝ (F.S i).f y z)^2 := by
  have h : fderiv ℝ (F.Y i) y z = _ := (F.S i).X_fderiv y z
  rw [h,norm_add_sq_real,inner_smul_right,real_inner_comm,plane_inner,Submodule.norm_coe,
    (F.S i).L.norm_map,norm_smul,norm_eq_of_mem_sphere,Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem height_bound (i : ι) (y z : X) :
    |fderiv ℝ (F.S i).f y z| ≤ 4/3*(F.K * F.η i) * ‖z‖ :=
  ((fderiv ℝ (F.S i).f y).le_opNorm z).trans (mul_le_mul_of_nonneg_right
    ((F.S i).slope_le (F.C i).seed ((F.small i).trans (by norm_num)) (F.close i) y)
      (norm_nonneg z))

theorem size_nonneg (i : ι) : 0 ≤ F.K * F.η i := mul_nonneg F.K_nonneg (F.nonneg i)

theorem height_sq (i : ι) (y z : X) : (fderiv ℝ (F.S i).f y z)^2 ≤ 1/144 * ‖z‖^2 := by
  have h := F.height_bound i y z
  have hs := F.small i
  have h' : |fderiv ℝ (F.S i).f y z| ≤ 1/12 * ‖z‖ :=
    h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))
  rw [← sq_abs]
  calc
    _ ≤ (1/12*‖z‖)^2 := pow_le_pow_left₀ (abs_nonneg _) h' 2
    _ = _ := by ring

/-- The planes of the sections with the induced metrics. -/
def P (i : ι) : Comparable 2 where
  one_le := by norm_num
  g := F.planeForm i
  smooth := F.tame_plane.coef.smooth i
  symm y v z := dot_symm (F.C i) (F.r i) (F.Y i y) _ _
  bounds y v := by
    have h := F.elliptic i (F.Y i y) (fderiv ℝ (F.Y i) y v)
    have hn := F.tangent_norm i y v
    have hs := F.height_sq i y v
    have hp := sq_nonneg (fderiv ℝ (F.S i).f y v)
    have hv := sq_nonneg ‖v‖
    change (2:ℝ)⁻¹ * ‖v‖^2 ≤ field (F.C i).g (F.Y i y) (fderiv ℝ (F.Y i) y v)
      (fderiv ℝ (F.Y i) y v) ∧ field (F.C i).g (F.Y i y) (fderiv ℝ (F.Y i) y v)
      (fderiv ℝ (F.Y i) y v) ≤ 2 * ‖v‖^2
    rw [hn] at h
    constructor <;> linarith [h.1,h.2]

theorem P_matrix (i : ι) (y : X) : (F.P i).matrix y = (F.S i).gamma (F.C i).g y := by
  ext j k
  exact ((F.S i).gamma_apply (F.C i).g y j k).symm

theorem half_gamma : Half F.η (fun i y => fderiv ℝ (F.P i).matrix y) :=
  (F.tame_plane.clm formMatrix).slope

/-- The induced matrices are close to the identity. -/
theorem P_near (i : ι) (y : X) : ‖(F.P i).matrix y - 1‖ ≤ 20 * F.K * F.η i := by
  have hb (j k : Fin 2) : |((F.P i).matrix y - 1) j k| ≤ 5*(F.K*F.η i) := by
    let a := fderiv ℝ (F.Y i) y (axis j)
    let b := fderiv ℝ (F.Y i) y (axis k)
    let s := fderiv ℝ (F.S i).f y (axis j)
    let t := fderiv ℝ (F.S i).f y (axis k)
    have ha : a = ((F.S i).L (axis j)).val + s • (F.w i).val := (F.S i).X_fderiv y _
    have hc : b = ((F.S i).L (axis k)).val + t • (F.w i).val := (F.S i).X_fderiv y _
    have hx (m : Fin 2) : ‖(axis m : X)‖ = 1 := by
      simp [axis]
    have hi : ⟪a,b⟫ = (1 : Mat) j k + s*t := by
      have h₁ : ⟪((F.S i).L (axis j)).val,(F.w i).val⟫ = 0 := by rw [real_inner_comm,plane_inner]
      have h₂ : ⟪((F.S i).L (axis j)).val,((F.S i).L (axis k)).val⟫ = (1 : Mat) j k := by
        rw [← Submodule.coe_inner,(F.S i).L.inner_map_map,Matrix.one_apply]
        simpa only [EuclideanSpace.basisFun_apply,axis] using
          (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_ite j k
      rw [ha,hc,inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
        real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,plane_inner,h₁,h₂,
        sphere_inner]
      ring
    have hm := (form_near ((F.C i).g (F.Y i y)) a b).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (F.metric i _) (norm_nonneg a)) (norm_nonneg b))
    have hp (m : Fin 2) : ‖fderiv ℝ (F.Y i) y (axis m)‖ ≤ 2 := by
      have := (fderiv ℝ (F.Y i) y).le_of_opNorm_le (F.tangent_bound i y) (axis m)
      rwa [hx,mul_one] at this
    have hs (m : Fin 2) : |fderiv ℝ (F.S i).f y (axis m)| ≤ 4/3*(F.K*F.η i) := by
      have := F.height_bound i y (axis m)
      rwa [hx,mul_one] at this
    have hz := F.size_nonneg i
    have hab : F.K*F.η i*‖a‖*‖b‖ ≤ 4*(F.K*F.η i) := by
      have h₁ : ‖a‖*‖b‖ ≤ 2*2 := mul_le_mul (hp j) (hp k) (norm_nonneg _) (by norm_num)
      nlinarith
    have hst : |s*t| ≤ F.K*F.η i := by
      rw [abs_mul]
      have h₁ : |s| * |t| ≤ (4/3*(F.K*F.η i))*(4/3*(F.K*F.η i)) :=
        mul_le_mul (hs j) (hs k) (abs_nonneg _) (by positivity)
      nlinarith [F.small i]
    have he : ((F.P i).matrix y - 1) j k = (form ((F.C i).g (F.Y i y)) a b - ⟪a,b⟫) + s*t := by
      rw [hi,Matrix.sub_apply]
      change form ((F.C i).g (F.Y i y)) a b - _ = _
      ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith)
  exact (matrix_norm_sum _ hb).trans (by linarith)

/-- The initial coordinate size of the planes of a family. -/
theorem coordinate_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ i,
    Root.coordinate (F.P i) ≤ ENNReal.ofReal (A * F.η i) := by
  obtain ⟨A,hA,h⟩ := coordinate_family F.half_gamma F.nonneg F.size_bound
    (ε := fun i => 20*F.K*F.η i)
    (fun i => mul_nonneg (mul_nonneg (by norm_num) F.K_nonneg) (F.nonneg i)) F.P_near
  refine ⟨A*(20*F.K+1),mul_nonneg hA (by linarith [F.K_nonneg]),fun i =>
    (h i).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))⟩

theorem root_eq (i : ι) (y : X) : (F.S i).E (F.C i).g y = Root.matrix (F.P i) y := by
  rw [Bootstrap.Root.matrix_eq,P_matrix]
  rfl

theorem frame_eq (i : ι) (a : Fin 2) (y : X) :
    (F.S i).frame (F.C i).g a y = Root.frame (F.P i) y a := by
  rw [Section.frame,← Sobolev.sum_coord_axis (Root.frame (F.P i) y a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [root_eq,Bootstrap.Root.entries]
  exact congrArg (· • axis j) (congrFun (congrFun (Bootstrap.Root.matrix_symm (F.P i) y) j) a)

theorem tame_frame (a : Fin 2) : Tame F.η (fun i y => Root.frame (F.P i) y a) :=
  frame_tame F.half_gamma F.nonneg F.size_bound a

/-- The ambient orthonormal tangent vectors. -/
theorem tame_tangent (a : Fin 2) : Tame F.η (fun i y => (F.S i).tangent (F.C i).g a y) := by
  have h := Tame.bilin (ContinuousLinearMap.id ℝ (X →L[ℝ] Ambient)) F.tame_T (F.tame_frame a)
  have he : (fun i y => (F.S i).tangent (F.C i).g a y) = fun i y =>
      ContinuousLinearMap.id ℝ (X →L[ℝ] Ambient) (fderiv ℝ (F.Y i) y) (Root.frame (F.P i) y a) :=
    funext fun i => funext fun y => by rw [Section.tangent_eq,frame_eq]; rfl
  rw [he]
  exact h

end Family
end Curvature.Optical.InitialCap
