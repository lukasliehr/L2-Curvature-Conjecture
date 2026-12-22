import Curvature.Initial.HorizontalTensor.Frame
import Curvature.Initial.HorizontalDerivatives.Basic
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Derivative

/-!
# Cartesian slots in the covariant derivative

For `st:fd062-2:products`, the ambient derivative on the closed
strip is evaluated only along the two graph tangent directions.
The action on each upper and lower index is kept explicit.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalTensor
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open ForcedStrip
open ForcedStrip (Phase Types Slot AmbientTensor)
open ForcedStrip.Norms (Horizontal Represents size leafLp)
open ForcedStrip.Leaf (ComplexField Columns part combined pull tensorSize lpRow SmoothRow
  MeasurableRow TestRow derivativeColumns columnSize columnNorm hRow FirstOrderGraph Completed)
open HorizontalCalculus (LeafData symbols)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {r t : ℕ}

open RicciCoordinates (field Γ)
open ForcedStrip.VectorTrace.Elliptic (tensorLinear)
open HorizontalDerivatives (smooth_within)

def connection (g : Field) (x v : Ambient) : Mat 3 :=
  Tensor.frameMatrix (RicciCoordinates.basis 3) (Chart.christoffel (field g) x v)

theorem connection_entry (g : Field) (x v : Ambient) (i j : Fin 3) :
    connection g x v i j = Chart.christoffel (field g) x v (axis j) i := by
  rw [connection,Tensor.frameMatrix_apply,Module.Basis.dualBasis_apply,
    RicciCoordinates.basis_repr,RicciCoordinates.basis_apply]
  rfl

include h in
theorem metric_data : Local.SmoothData g 0 := by
  exact ⟨h.smooth,contDiff_const,h.metric,fun _ => Matrix.isSymm_zero⟩

include h in
theorem connection_sum (x v : Ambient) (i j : Fin 3) :
    connection g x v i j = ∑ l, v l * Γ g i l j x := by
  have hh (l) : Γ g i l j x = Chart.christoffel (field g) x (axis l) (axis j) i :=
    RicciCoordinates.Γ_chart (metric_data h).patch.metric₂ h.smooth.contDiffOn (mem_univ x) i l j
  let L : Ambient →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp ((Chart.christoffel (field g) x).flip (axis j))
  simp_rw [connection_entry,hh]
  change L v = ∑ l, v l * L (axis l)
  conv_lhs => rw [← Sobolev.sum_coord_axis v]
  simp only [map_sum,map_smul,smul_eq_mul]

include h in
theorem connection_le (y v : Plane) (i j : Fin 3) :
    |connection g (F.X w (s,y)) (F.push w s y v) i j| ≤ 9 * ‖v‖ * symbols g F w s y := by
  rw [connection_sum h]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hi (l : Fin 3) :
      |F.push w s y v l * Γ g i l j (F.X w (s,y))| ≤ 3 * ‖v‖ * symbols g F w s y := by
    rw [abs_mul]
    exact mul_le_mul ((PiLp.norm_apply_le _ _).trans (push_norm h y v))
      (PiLp.norm_apply_le (Low.symbols g (F.X w (s,y))) (i,l,j)) (abs_nonneg _) (by positivity)
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans_eq (by simp; ring)

def directional (F : Phase) (g : Field) (w : Sphere)
    (u : ComplexField r t) (x : Ambient) (I : Slot r t) : Ambient →ₗ[ℝ] ℂ where
  toFun v := (F.tensorD g w (part Complex.re u) x v I : ℂ) +
    Complex.I * (F.tensorD g w (part Complex.im u) x v I : ℂ)
  map_add' v z := by
    let A := tensorLinear F g w (part Complex.re u) x
    let B := tensorLinear F g w (part Complex.im u) x
    change (A (v+z) I : ℂ) + Complex.I * (B (v+z) I : ℂ) =
      ((A v I : ℂ) + Complex.I * (B v I : ℂ)) + ((A z I : ℂ) + Complex.I * (B z I : ℂ))
    simp only [map_add,PiLp.add_apply,Complex.ofReal_add]
    ring
  map_smul' c v := by
    let A := tensorLinear F g w (part Complex.re u) x
    let B := tensorLinear F g w (part Complex.im u) x
    change (A (c • v) I : ℂ) + Complex.I * (B (c • v) I : ℂ) =
      c • ((A v I : ℂ) + Complex.I * (B v I : ℂ))
    simp only [map_smul,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.real_smul]
    ring

def slots (L : Mat 3) (z : Slot r t → ℂ) (I : Slot r t) :=
  (∑ i, ∑ k, (L (I.1 i) k : ℂ) * z (Function.update I.1 i k,I.2)) -
    ∑ j, ∑ k, (L k (I.2 j) : ℂ) * z (I.1,Function.update I.2 j k)

variable {u : ComplexField r t}

theorem part_diff (hu : SmoothRow F w s u) (L : ℂ →L[ℝ] ℝ)
    {x : Ambient} (hx : x ∈ F.P w s) (v : Ambient) (I : Slot r t) :
    fderivWithin ℝ (part L u) (F.S w) x v I =
      L (fderivWithin ℝ (u I) (F.S w) x v) := by
  have hi (i) := L.hasFDerivAt.comp_hasFDerivWithinAt x
    ((smooth_within (hu i) hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hd : DifferentiableWithinAt ℝ (part L u) (F.S w) x :=
    (differentiableWithinAt_piLp 2).mpr fun i => (hi i).differentiableWithinAt
  have he := (EuclideanSpace.proj (𝕜 := ℝ) I).hasFDerivAt.comp_hasFDerivWithinAt x
    hd.hasFDerivWithinAt
  have hu' := F.unique w x hx.1
  exact DFunLike.congr_fun ((he.fderivWithin hu').symm.trans ((hi I).fderivWithin hu')) v

theorem slot_formula (hu : SmoothRow F w s u) (hs : s ∈ times 2) (y v : Plane)
    (I : Slot r t) :
    directional F g w u (F.X w (s,y)) I (F.push w s y v) =
      fderiv ℝ (pull F w s (u I)) y v +
        slots (connection g (F.X w (s,y)) (F.push w s y v)) (fun J => pull F w s (u J) y) I := by
  have hx := HorizontalDerivatives.mem F w hs y
  let z := F.X w (s,y)
  let Y := F.push w s y v
  have he : fderiv ℝ (pull F w s (u I)) y v = fderivWithin ℝ (u I) (F.S w) z Y :=
    HorizontalDerivatives.pull_diff hs (hu I) y v
  have hr := part_diff hu Complex.reCLM hx Y I
  have hi := part_diff hu Complex.imCLM hx Y I
  change fderivWithin ℝ (part Complex.re u) (F.S w) z Y I =
    (fderivWithin ℝ (u I) (F.S w) z Y).re at hr
  change fderivWithin ℝ (part Complex.im u) (F.S w) z Y I =
    (fderivWithin ℝ (u I) (F.S w) z Y).im at hi
  rw [he]
  simp only [directional,LinearMap.coe_mk,AddHom.coe_mk,Phase.tensorD,array,WithLp.ofLp_toLp,
    Tensor.covar_apply,entries,Matrix.of_apply]
  rw [hr,hi]
  apply Complex.ext <;>
    simp [slots,connection,part,pull,Complex.re_sum,Complex.im_sum,sub_eq_add_neg,add_assoc]

end Curvature.Initial.HorizontalTensor
