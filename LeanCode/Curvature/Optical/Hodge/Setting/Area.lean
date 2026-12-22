import Curvature.Optical.Hodge.Setting.Contractions
import Curvature.Optical.ParallelFrame.Transport
import Curvature.Optical.SectionCurl.Commutator.Rotation

/-!
# The oriented area form and its time derivative

Definition `st:hodge:setting`(1),(2),(4). In the parameter orientation
the form is J times the Cartesian area form. In any positive parallel
orthonormal pair it is the alternating product of the dual covectors.
The connection annihilates both the metric and the area form.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Optical.Hodge

open ClosedData
open Sharp (X)
open Sharp.Frame (basis Basis₂ SlabField)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} {z : ℝ × X}

local notation "D" => ClosedData.cylinder 0 s X

namespace Geometry
variable (G : Geometry s E M)

def euclideanArea : Chart.Form X :=
  let c := fun i => (basis.coord i).toContinuousLinearMap
  (c 0).smulRight (c 1) - (c 1).smulRight (c 0)

def areaForm (z : ℝ × X) : Chart.Form X := G.J z • euclideanArea

def ε : SlabField 0 2 := fun z => Tensor.ofBilinear (G.areaForm z).toBilinForm

theorem areaForm_apply (z : ℝ × X) (v w : X) :
    G.areaForm z v w = G.J z * basis.det ![v,w] := by
  rw [areaForm,smul_apply,smul_apply,smul_eq_mul,Basis.det_apply,Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [mul_comm (basis.repr w 0)]
  rfl

theorem areaForm_ortho (hz : z ∈ D) {e : Basis₂} (he : Observer.OrthoFrame (G.γ z).toBilinForm e)
    (ho : 0 < (Tensor.transition e basis).det) : G.areaForm z (e 0) (e 1) = 1 := by
  have hm : LinearMap.BilinForm.toMatrix e (G.γ z).toBilinForm = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,Matrix.one_apply]
    exact he i j
  have ht : Tensor.transition e basis = basis.toMatrix e := by
    ext i j
    rw [Tensor.transition_apply,Basis.dualBasis_apply,Basis.toMatrix_apply]
  have hh : (basis.toMatrix e).det * (G.gram z).det * (basis.toMatrix e).det = 1 := by
    rw [← Matrix.det_one (n := Fin 2) (R := ℝ),← hm,
      ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix basis e,
      Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    rfl
  rw [ht] at ho
  rw [G.areaForm_apply,show ![e 0,e 1] = ⇑e by funext i; fin_cases i <;> rfl,Basis.det_apply]
  apply (sq_eq_sq₀ (mul_pos (G.J_pos hz) ho).le zero_le_one).mp
  rw [mul_pow,J,Real.sq_sqrt (G.det_pos hz).le,one_pow]
  exact (by ring : _ = (basis.toMatrix e).det * (G.gram z).det * (basis.toMatrix e).det).trans hh

theorem Dt_metric (hz : z ∈ D) : G.Dt G.metric z = 0 := G.P.Dt_γ hz

theorem Dt_Z (hz : z ∈ D) (i : Fin 2) :
    Tensor.vectorEquiv X (G.Dt (Sharp.Frame.SlabField.coordinate i) z) = G.A z (basis i) :=
  G.P.Dt_coordinate hz i

theorem time_γ (hz : z ∈ D) (v w : X) :
    HasDerivWithinAt (fun t => G.γ (t,z.2) v w) (2 * bilinear (G.K z) v w) (Icc 0 s) z.1 :=
  G.P.metric_derivative (G.on_face hz) v w

def sectionData : SectionCurl.Data s where
  time := G.time
  γ t y := G.γ (t,y)
  smooth := G.γ_smooth
  metric _ ht := G.γ_metric ht
  A := G.A
  connection := G.A_smooth
  compatible t ht x v w := G.P.compatible (z := (t,x)) ⟨ClosedData.mem ht,mem_univ _⟩ v w
  n := G.n
  lapse := G.n_smooth
  positive z hz := G.P.n_pos (z := z) ⟨hz,mem_univ _⟩
  χ := G.χ
  smooth_χ i j z hz := (G.P.smooth_χ (z := z) ⟨hz,mem_univ _⟩ i j).regular hz
  symmetric z hz v w := G.P.χ_symm (z := z) ⟨hz,mem_univ _⟩ v w

end Geometry

namespace Setting
variable (H : Setting s E M)

theorem ortho (hz : z ∈ D) :
    Observer.OrthoFrame (H.γ z).toBilinForm (H.e z.1 z.2) := H.parallel.ortho _ hz.1 _

theorem area_frame (hz : z ∈ D) : H.areaForm z (H.e z.1 z.2 0) (H.e z.1 z.2 1) = 1 :=
  H.areaForm_ortho hz (H.ortho hz) (H.positive z.1 hz.1 z.2)

theorem parallel_column (hz : z ∈ D) (i : Fin 2) :
    H.Dt (Sharp.Frame.SlabField.vector (fun y => H.e y.1 y.2 i)) z = 0 := by
  apply (Tensor.vectorEquiv X).injective
  change Tensor.vectorEquiv X (SectionCurl.Dt _ H.A _ (z.1,z.2)) = _
  rw [ParallelFrame.dt_vector H.time.1 hz.1 H.A (H.parallel.derivative z.1 hz.1 z.2 i),
    map_zero,neg_add_cancel]

end Setting
end Curvature.Optical.Hodge
