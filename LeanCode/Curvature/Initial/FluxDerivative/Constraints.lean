import Curvature.Initial.ForcedStrip.Phase.Contractions
import Curvature.Initial.Annulus.Auxiliary.Basic
import Curvature.Initial.PrefixTilt.Second
import Curvature.Extension.Classical.Boundary.Weak.Source

/-!
# Cartesian constraints in a normalized graph chart

For `st:fd069-2:differentiated`, identify the two geometric defects
without assuming any angular family or any uniform bound on the
defects. The frame contractions use symmetry of the original k.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FluxDerivative
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed)
open RicciCoordinates (Mat form field)
open Continuity (times box frame length)
open Local (rotate)
open Sobolev (axis)
local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip (frame_product frame_derivative)
open Continuity (tensorLength norm₂)
variable {g k : Field} (h : Local.SmoothData g k)

include h

theorem normK (x : Ambient) : tensorLength g k x ^ 2 = Extension.Classical.normKsq g k x := by
  let T := field k x
  let e := frame (g x)
  have he (j i : Fin 3) : T (axis j) (axis i) = k x i j :=
    (RicciCoordinates.form_axis _ j i).trans ((h.symm x).apply i j)
  have h₁ (n : Fin 3) :
      (∑ m, T (e n) (e m) ^ 2) =
       ∑ i, ∑ a, (g x)⁻¹ i a * (T (e n) (axis i) * T (e n) (axis a)) := by
    simp only [sq]
    exact frame_product (h.positive x) (T (e n)) (T (e n))
  have h₂ (i a : Fin 3) :
      (∑ n, T (e n) (axis i) * T (e n) (axis a)) =
        ∑ j, ∑ b, (g x)⁻¹ j b * (k x i j * k x a b) := by
    simpa only [ContinuousLinearMap.flip_apply,he] using!
      frame_product (h.positive x) (T.flip (axis i)) (T.flip (axis a))
  rw [tensorLength,norm₂,Real.sq_sqrt (by positivity),Extension.Classical.normKsq]
  change (∑ n, ∑ m, T (e n) (e m)^2) = _
  simp_rw [h₁]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,h₂]
  simp only [Finset.mul_sum,mul_assoc]

theorem scalar (x : Ambient) :
    Annulus.E g k x = Chart.scalarCurvature (field g) x - tensorLength g k x ^ 2 := by
  rw [Annulus.E,Annulus.scalar h.patch (mem_univ x),normK h]

theorem momentum (x v : Ambient) : ⟪Annulus.J g k x,v⟫ =
    ∑ i, Chart.formD (field g) (field k) x (frame (g x) i) (frame (g x) i) v := by
  let T := Chart.covDeriv (Chart.christoffel (field g)) ((Chart.covTwo (E := Ambient)) ∘ field k) x
  let e := frame (g x)
  have he (j : Fin 3) : Annulus.J g k x j = ∑ n, T ![e n,e n,axis j] := by
    rw [frame_derivative (h.positive x)]
    exact (Annulus.div h.patch (mem_univ x) j).symm
  have ht (n : Fin 3) : T ![e n,e n,v] = ∑ j, v j * T ![e n,e n,axis j] := by
    let L := ((T.curryLeft (e n)).curryLeft (e n)).curryLeft
    let M := (ContinuousMultilinearMap.apply ℝ _ ℝ (Fin.elim0 : Fin 0 → Ambient)).comp L
    change M v = ∑ j, v j * M (axis j)
    simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg M (Sobolev.sum_coord_axis v)).symm
  change _ = ∑ n, T ![e n,e n,v]
  simp_rw [ht]
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,Finset.sum_comm]
  simp only [dotProduct,he,Finset.mul_sum]

theorem smooth_momentum : ContDiff ℝ ∞ (Annulus.J g k) :=
  contDiffOn_univ.mp (Extension.Classical.Boundary.divergence_smooth
    (Ω := ⊤) h.metric.contDiffOn h.tensor.contDiffOn (fun z _ => h.positive z))

end Curvature.Initial.FluxDerivative
