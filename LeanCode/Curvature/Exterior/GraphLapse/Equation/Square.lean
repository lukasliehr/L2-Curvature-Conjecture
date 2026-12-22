import Curvature.Exterior.GraphLapse.Equation.Operator
import Curvature.Exterior.LapseEquation.Coordinate

/-!
# Squared second-form length in a transported basis

For `st:fd094-1:graph-lapse`, the physical basis need not be
orthonormal. Both inverse matrices in the contraction are inverses of
its Gram matrix, and each second form contributes the scale once.
-/

open Module Set
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Interior (Space)
open Parabolic.Graph (Field)
open RicciCoordinates (field)
open Initial.Continuity (tensorLength)

theorem scaled_square {p : Parameters} {η : ℝ} {f : Fields} (d : Input p η f)
    {t : ℝ} (ht : t ∈ Icc 0 f.S) (x : Space) (a : ℝ) (b : Basis (Fin 3) ℝ Space)
    {h l : Field} {z : Space} (hg : Chart.gram (field (f.spatial t) x) b = h z)
    (hk : ∀ i j, l z i j = a * field (f.k t) x (b i) (b j)) :
    W h l z = a^2 * tensorLength (f.spatial t) (f.k t) x ^ 2 := by
  obtain ⟨E,hv⟩ := d.geometry.extension (Input.point_mem (f := f) ht x)
  have hz : (t,x) ∈ LapseEquation.region E := hv
  have eq := (LapseEquation.block E).normSq_coordinates hz b
  simp only [(LapseEquation.block E).raised_coordinates hz b,
    LapseEquation.square E d hz ht,LapseEquation.second_form E d hz ht,
    LapseEquation.spatial_value E hz ht,hg] at eq
  rw [W_apply,eq]
  simp only [A,hk,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

end Curvature.Exterior.GraphLapse
