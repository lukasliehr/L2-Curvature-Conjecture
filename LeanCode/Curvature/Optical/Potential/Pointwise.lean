import Curvature.Optical.Acceleration
import Curvature.Optical.Potential.Regular

/-!
# The scalar equation in each pair of frame slots

Raising the first argument of χ gives the matrix products in the
order χ k and χ χ. A fixed component of the two-vector of curvatures
enters through the same linear map as the weak potential.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Potential

open NormalFoliation OrientedVolume Atlas ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂)
open Bel.Null (Index)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} {H : BroadFace.Chart s Λ E M}
    {χ : OpenPartialHomeomorph M E} {z : Base}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => cylinder 0 s X
local notation "W" => cylinder 0 s E

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Frame
variable (f : Frame H)

theorem product_entry (C : Coordinates H z) (hz : z ∈ D)
    (Q : Chart.Form (ℝ × E)) (i j : Index) :
    let T := H.d.chiSharpIn C.atlas (H.mem hz) C.mem
    let e := f.basisIn C.atlas hz C.mem
    Q (T (e i)).val (e j).val = ∑ l, f.B i l z * Q (e l).val (e j).val := by
  intro T e
  have he := f.basisIn_ortho C.atlas hz C.mem
  have hc (l : Index) : e.repr (T (e i)) l = f.B i l z := by
    refine (he.coord _ l).symm.trans ?_
    exact (H.d.chiSharpIn_pair C.atlas (H.mem hz) C.mem (e i) (e l)).trans
      (H.chi_chart C.atlas hz C.mem _ _).symm
  have h := congrArg (H.d.screenIn C.atlas (H.mem hz) C.mem).plane.subtype
    (e.sum_repr (T (e i)))
  simp only [map_sum,map_smul,hc,Submodule.subtype_apply] at h
  rw [← h]
  simp only [map_sum,map_smul,smul_eq_mul,sum_apply,smul_apply]

theorem k_product (C : Coordinates H z) (hz : z ∈ D) (i j : Index) :
    let e := f.basisIn C.atlas hz C.mem
    H.d.kPIn C.chart (H.transport.ΦIn C.chart z)
      (H.d.chiSharpIn C.atlas (H.mem hz) C.mem (e i)).val (e j).val =
        ∑ l, f.B i l z * f.K l j z := by
  dsimp only
  rw [f.product_entry C hz]
  refine Finset.sum_congr rfl fun l _ => congrArg (f.B i l z * ·) ?_
  exact (H.kP_chart C.atlas hz C.mem _ _).symm

theorem chi_product (C : Coordinates H z) (hz : z ∈ D) (i j : Index) :
    let e := f.basisIn C.atlas hz C.mem
    H.d.chiIn C.chart (H.transport.ΦIn C.chart z)
      (H.d.chiSharpIn C.atlas (H.mem hz) C.mem (e i)).val (e j).val =
        ∑ l, f.B i l z * f.B l j z := by
  dsimp only
  rw [f.product_entry C hz]
  refine Finset.sum_congr rfl fun l _ => congrArg (f.B i l z * ·) ?_
  exact (H.chi_chart C.atlas hz C.mem _ _).symm

theorem spatial_equation (hz : z ∈ region s) (i j : Index) :
    f.spatial i j z =
      fderiv ℝ (f.K i j) z time + (1/2) * fderiv ℝ (f.B i j) z time -
        (1/2) * component i j (curvature H z) + f.lower i j z := by
  have ht := inside hz
  let C := coordinates H ht
  let e := f.basisIn C.atlas ht C.mem
  let y := H.transport.ΦIn C.chart z
  let o := (timeFirst H.o.basis).orientation
  have hk := time_value hz (f.K_one i j)
    ((H.kP_list_derivative f.e f.smooth f.parallel C.atlas ht C.mem i j).hasDerivAt
      (Icc_mem_nhds hz.1.1 hz.1.2))
  have hb := time_value hz (f.B_one i j)
    (H.chi_list_riccati f.e f.smooth f.parallel C.atlas hz.1 C.mem i j)
  have ha := H.d.acceleration_identity C.atlas (H.mem ht) C.mem o (e i) (e j)
  have hc := f.curvatureAt_component C ht i j
  have h₁ : H.d.kPIn C.chart y (e i).val (e j).val = f.K i j z :=
    (H.kP_chart C.atlas ht C.mem _ _).symm
  have h₂ : H.d.chiIn C.chart y (e i).val (e j).val = f.B i j z :=
    (H.chi_chart C.atlas ht C.mem _ _).symm
  have h₃ (l) : H.d.kappaBarIn C.chart y (e l).val = f.F l z :=
    (H.kappaBar_chart C.atlas ht C.mem _).symm
  have hd : H.d.dIn C.chart y = H.d.defect (H.Φ z) :=
    (H.d.d_coordinates C.atlas (H.mem ht) C.mem).symm
  have hp := f.k_product C ht i j
  have hq := f.chi_product C ht i j
  dsimp only at ha hc hp hq
  rw [spatial,dif_pos ht,curvature_eq H ht,hk,hb,lower]
  rw [f.spatialAt_apply C ht,hc]
  erw [ha,hp,hq,h₁,h₂,h₃,h₃,hd]
  ring!

end Frame
end Curvature.Optical.Potential
