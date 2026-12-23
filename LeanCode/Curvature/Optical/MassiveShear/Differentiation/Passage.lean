import Curvature.Geometry.ChartChange
import Curvature.Measure.Transport
import Curvature.Optical.Massive.Blocks.Plane

/-!
# Isometries between framed planes

For `st:a19-massive-shear:differentiation`. Two charts of the same cut differ by an isometry of
their plane metrics. The matrix between the two orthonormal frames is orthogonal, possibly with
determinant `-1`, and its derivative is the difference of the two connections. The areas agree.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.MassiveShear

open Massive (Plane)
open Sharp (X)

/-- An isometry of two framed planes in their global charts. -/
structure Passage (L₁ L₂ : Plane) where
  map : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) X X ∞
  isometry : ∀ x u v, L₁.g x u v = L₂.g (map x) (fderiv ℝ map x u) (fderiv ℝ map x v)

namespace Passage

variable {L₁ L₂ : Plane} (m : Passage L₁ L₂) (x : X)

theorem smooth : ContDiff ℝ ∞ m.map := m.map.contMDiff.contDiff
theorem smooth_symm : ContDiff ℝ ∞ m.map.symm := m.map.symm.contMDiff.contDiff

theorem map_fderiv (y w : X) :
    fderiv ℝ m.map (m.map.symm y) (fderiv ℝ m.map.symm y w) = w := by
  have h₁ := (m.smooth.differentiable (by simp) (m.map.symm y)).hasFDerivAt
  have h₂ := (m.smooth_symm.differentiable (by simp) y).hasFDerivAt
  have h := h₁.comp y h₂
  have he : ⇑m.map ∘ ⇑m.map.symm = id := funext m.map.apply_symm_apply
  rw [he] at h
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_id y)) w

/-- The inverse isometry. -/
def symm : Passage L₂ L₁ where
  map := m.map.symm
  isometry y u v := by
    rw [m.isometry,m.map.apply_symm_apply,m.map_fderiv,m.map_fderiv]

theorem chart (L : Plane) : Curvature.Chart.IsMetricOn L.g univ :=
  ⟨isOpen_univ,L.smooth.contDiffOn,fun x _ => L.metric.symm x,fun x _ =>
    Curvature.Chart.Form.invertible_of_injective (L.metric.nondegenerate x)⟩

theorem pullback : Curvature.Chart.MetricPullbackOn m.map L₁.g L₂.g univ univ univ where
  source := chart L₁
  target := chart L₂
  smooth := m.smooth.contDiffOn
  unique := uniqueDiffOn_univ
  subset := subset_rfl
  mapsTo := mapsTo_univ _ _
  dim := rfl
  metric x _ := m.isometry x

/-- The areas of the two charts correspond. -/
theorem preserving : MeasurePreserving m.map L₁.area L₂.area := by
  have h := Transport.metric_volume m.map L₁.metric.toSmoothMetric L₂.metric.toSmoothMetric
    (funext fun x => by
      ext u v
      rw [inducedField_apply,mfderiv_eq_fderiv]
      exact (m.isometry x u v).symm)
    (EuclideanSpace.basisFun (Fin 2) ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ)
  rwa [L₁.area_metric,L₂.area_metric] at h

/-- The components of the first frame in the second one. -/
def R (a j : Fin 2) : ℝ := L₂.g (m.map x) (fderiv ℝ m.map x (L₁.e x j)) (L₂.e (m.map x) a)

theorem R_smooth (a j : Fin 2) : ContDiff ℝ ∞ fun x => m.R x a j :=
  ((L₂.smooth.comp m.smooth).clm_apply ((m.smooth.fderiv_right (m := ∞) (by simp)).clm_apply
    (L₁.regular j))).clm_apply ((L₂.regular a).comp m.smooth)

/-- Expansion of a vector in the frame of a plane. -/
theorem expand (L : Plane) (y v : X) : v = ∑ a, L.g y v (L.e y a) • L.e y a :=
  ((L.e y).sum_repr v).symm.trans (Finset.sum_congr rfl fun a _ =>
    congrArg (· • L.e y a) ((L.orthogonal y).coord v a).symm)

theorem frame (j : Fin 2) : fderiv ℝ m.map x (L₁.e x j) = ∑ a, m.R x a j • L₂.e (m.map x) a :=
  expand L₂ (m.map x) _

/-- The matrix between the frames is orthogonal. -/
theorem ortho (i j : Fin 2) : ∑ a, m.R x a i * m.R x a j = if i = j then 1 else 0 := by
  rw [← L₁.ortho x i j,m.isometry,m.frame x i,map_sum,_root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,smul_apply,smul_eq_mul]
  exact congrArg (m.R x a i * ·) (L₂.metric.symm (m.map x) _ _)

theorem ortho' (a b : Fin 2) : ∑ j, m.R x a j * m.R x b j = if a = b then 1 else 0 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (m.R x)
  have h₁ : Q.transpose * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact m.ortho x i j
  have h₂ : Q * Q.transpose = 1 := mul_eq_one_comm.mp h₁
  have h₃ := congrFun (congrFun h₂ a) b
  rwa [Matrix.mul_apply,Matrix.one_apply] at h₃

/-- The inverse isometry has the transposed matrix. -/
theorem symm_R (a j : Fin 2) : m.symm.R (m.map x) a j = m.R x j a := by
  have h₁ : m.symm.map (m.map x) = x := m.map.symm_apply_apply x
  have h₂ : fderiv ℝ m.map x (fderiv ℝ m.symm.map (m.map x) (L₂.e (m.map x) j)) =
      L₂.e (m.map x) j := by
    have h := m.map_fderiv (m.map x) (L₂.e (m.map x) j)
    rwa [m.map.symm_apply_apply] at h
  rw [R,h₁,m.isometry,h₂]
  exact L₂.metric.symm (m.map x) _ _

/-- The covariant derivative of the first frame, carried to the second chart. -/
theorem frame_cov (v : X) (j : Fin 2) : fderiv ℝ m.map x (fderiv ℝ (fun z => L₁.e z j) x v +
      Curvature.Chart.christoffel L₁.g x v (L₁.e x j)) =
    ∑ a, (m.R x a j • (fderiv ℝ (fun y => L₂.e y a) (m.map x) (fderiv ℝ m.map x v) +
      Curvature.Chart.christoffel L₂.g (m.map x) (fderiv ℝ m.map x v) (L₂.e (m.map x) a)) +
        fderiv ℝ (fun x => m.R x a j) x v • L₂.e (m.map x) a) := by
  have hφ := (m.smooth.differentiable (by simp) x).hasFDerivAt
  have hD := (((m.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x).hasFDerivAt
  have h₁ := ((L₁.regular j).differentiable (by simp) x).hasFDerivAt
  have h₂ (a : Fin 2) := ((L₂.regular a).differentiable (by simp) (m.map x)).hasFDerivAt
  have hR (a : Fin 2) := ((m.R_smooth a j).differentiable (by simp) x).hasFDerivAt
  have hY : HasFDerivAt (fun z => fderiv ℝ m.map z (L₁.e z j)) _ x := hD.clm_apply h₁
  have hZ : HasFDerivAt (fun z => ∑ a, m.R z a j • L₂.e (m.map z) a) _ x :=
    HasFDerivAt.fun_sum fun a _ => (hR a).smul ((h₂ a).comp x hφ)
  have he := DFunLike.congr_fun (hY.unique (hZ.congr_of_eventuallyEq
    (.of_forall fun z => m.frame z j))) v
  have hc := m.pullback.christoffel_map (mem_univ x) v (L₁.e x j)
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    _root_.sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply] at he
  rw [map_add,hc,m.frame x j]
  simp only [smul_add,Finset.sum_add_distrib,map_sum,map_smul] at he ⊢
  rw [← sub_eq_zero] at he ⊢
  rw [← he]
  abel

theorem omega_apply (L : Plane) (y v : X) (a b : Fin 2) : L.omega y v a b =
    L.g y (fderiv ℝ (fun z => L.e z b) y v) (L.e y a) +
      L.g y (Curvature.Chart.christoffel L.g y v (L.e y b)) (L.e y a) := by
  rw [Plane.omega,map_add,add_apply]

/-- The derivative of the matrix is the difference of the connections. -/
theorem R_deriv (v : X) (b j : Fin 2) : fderiv ℝ (fun x => m.R x b j) x v =
    ∑ l, L₁.omega x v l j * m.R x b l -
      ∑ a, L₂.omega (m.map x) (fderiv ℝ m.map x v) b a * m.R x a j := by
  have ht := congrArg (fun w => L₂.g (m.map x) w (L₂.e (m.map x) b)) (m.frame_cov x v j)
  have hu : fderiv ℝ m.map x (fderiv ℝ (fun z => L₁.e z j) x v +
      Curvature.Chart.christoffel L₁.g x v (L₁.e x j)) =
        ∑ l, L₁.omega x v l j • fderiv ℝ m.map x (L₁.e x l) := by
    conv_lhs => rw [expand L₁ x (fderiv ℝ (fun z => L₁.e z j) x v +
      Curvature.Chart.christoffel L₁.g x v (L₁.e x j))]
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
  rw [hu] at ht
  have h₁ : L₂.g (m.map x) (∑ l, L₁.omega x v l j • fderiv ℝ m.map x (L₁.e x l))
      (L₂.e (m.map x) b) = ∑ l, L₁.omega x v l j * m.R x b l := by
    rw [map_sum,_root_.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul,smul_apply,smul_eq_mul]; rfl
  have h₂ (a : Fin 2) : L₂.g (m.map x) (m.R x a j • (fderiv ℝ (fun y => L₂.e y a) (m.map x)
      (fderiv ℝ m.map x v) + Curvature.Chart.christoffel L₂.g (m.map x) (fderiv ℝ m.map x v)
        (L₂.e (m.map x) a)) + fderiv ℝ (fun x => m.R x a j) x v • L₂.e (m.map x) a)
          (L₂.e (m.map x) b) = L₂.omega (m.map x) (fderiv ℝ m.map x v) b a * m.R x a j +
            fderiv ℝ (fun x => m.R x a j) x v * if a = b then 1 else 0 := by
    rw [map_add,add_apply,map_smul,smul_apply,map_smul,smul_apply,L₂.ortho,smul_eq_mul,
      smul_eq_mul,mul_comm (m.R x a j)]
    rfl
  rw [h₁,map_sum,_root_.sum_apply,Finset.sum_congr rfl fun a _ => h₂ a,
    Finset.sum_add_distrib] at ht
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at ht
  rw [ht,add_sub_cancel_left]

/-- The connection form is linear in the direction. -/
theorem omega_sum (L : Plane) (y : X) (c : Fin 2 → ℝ) (w : Fin 2 → X) (a b : Fin 2) :
    L.omega y (∑ k, c k • w k) a b = ∑ k, c k * L.omega y (w k) a b := by
  simp only [Plane.omega,map_sum,map_smul,_root_.sum_apply,smul_apply,← Finset.sum_add_distrib,
    ← smul_add,smul_eq_mul]

end Passage

end Curvature.Optical.MassiveShear
