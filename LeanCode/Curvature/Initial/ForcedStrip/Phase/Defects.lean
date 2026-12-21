import Curvature.Initial.ForcedStrip.Phase.Contractions

/-!
# Intrinsic interpretation of the two strip defects

In `st:initial-angular:setting` (S1), the given coordinate
expressions agree with the scalar and covector obtained by
contraction in the ambient orthonormal frame.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip

open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Mat form field)
open Continuity (frame tensorLength norm₂)
open Sobolev (axis sum_coord_axis)

private theorem norm_square {g k : Field} {x : Ambient} (hp : (g x).PosDef) :
    tensorLength g k x ^ 2 = Extension.Classical.normKsq g k x := by
  let T := field k x
  let e := frame (g x)
  have he (i j : Fin 3) : T (axis i) (axis j) = k x i j :=
    RicciCoordinates.form_axis _ _ _
  have h₁ (n : Fin 3) :
      (∑ m, T (e n) (e m) ^ 2) =
       ∑ i, ∑ a, (g x)⁻¹ i a * (T (e n) (axis i) * T (e n) (axis a)) := by
    simp only [sq]
    exact frame_product hp (T (e n)) (T (e n))
  have h₂ (i a : Fin 3) :
      (∑ n, T (e n) (axis i) * T (e n) (axis a)) =
        ∑ j, ∑ b, (g x)⁻¹ j b * (k x j i * k x b a) := by
    simpa only [ContinuousLinearMap.flip_apply,he] using!
      frame_product hp (T.flip (axis i)) (T.flip (axis a))
  rw [tensorLength,norm₂,Real.sq_sqrt (by positivity),Extension.Classical.normKsq]
  change (∑ n, ∑ m, T (e n) (e m)^2) = _
  simp_rw [h₁]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,h₂]
  conv_lhs => simp only [Finset.mul_sum]
  have swap (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
      (∑ i, ∑ a, ∑ j, ∑ b, f i a j b) = ∑ j, ∑ b, ∑ i, ∑ a, f i a j b := by
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [swap]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {g k : Field} {CL ε : ℝ} (H : S1 CL ε g k)
include H

theorem S1.scalar_defect (x : Ambient) :
    Annulus.E g k x = Chart.scalarCurvature (field g) x - tensorLength g k x ^ 2 := by
  rw [Annulus.E,Annulus.scalar (Local.of_radius H.data).patch (mem_univ x),
    norm_square (H.data.positive x)]

theorem S1.momentum_defect (x v : Ambient) :
    ⟪Annulus.J g k x,v⟫ =
      ∑ n, Chart.formD (field g) (field k) x (frame (g x) n) (frame (g x) n) v := by
  let T := Chart.covDeriv (Chart.christoffel (field g)) ((Chart.covTwo (E := Ambient)) ∘ field k) x
  let e := frame (g x)
  have he (j : Fin 3) : Annulus.J g k x j = ∑ n, T ![e n,e n,axis j] := by
    rw [frame_derivative (H.data.positive x)]
    exact (Annulus.div (Local.of_radius H.data).patch (mem_univ x) j).symm
  have ht (n : Fin 3) : T ![e n,e n,v] = ∑ j, v j * T ![e n,e n,axis j] := by
    let L := ((T.curryLeft (e n)).curryLeft (e n)).curryLeft
    let M := (ContinuousMultilinearMap.apply ℝ _ ℝ (Fin.elim0 : Fin 0 → Ambient)).comp L
    change M v = ∑ j, v j * M (axis j)
    simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg M (sum_coord_axis v)).symm
  change _ = ∑ n, T ![e n,e n,v]
  simp_rw [ht]
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,Finset.sum_comm]
  simp only [dotProduct,he,Finset.mul_sum]

end Curvature.Initial.ForcedStrip
