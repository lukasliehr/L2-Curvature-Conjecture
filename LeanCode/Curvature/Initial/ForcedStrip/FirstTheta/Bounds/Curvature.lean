import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Norm
import Curvature.Initial.RicciNorm.Array

/-!
# Curvature on arbitrary Cartesian vectors

In `st:initial-angular:first-T`, first use the dimension-three
comparison on the metric frame. A single finite Cauchy inequality
then handles all four insertions with the same numerical constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (frame length ricciLength frame_resolution)
open Chart (curvatureValue ricci)
open DivCurl (spatialNorm blockNorm)
open VectorTrace.Elliptic (frame_sq)

set_option maxHeartbeats 620000

namespace Bounds

def array (g : Field) (x : Ambient) : FourArray Spatial := fun i j l m =>
  curvatureValue (field g) x (frame (g x) i) (frame (g x) j)
    (frame (g x) l) (frame (g x) m)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} (H : Datum τ CL ε g k F)

include H

theorem array_bound (x : Ambient) :
    spatialNorm (array g x) ≤ 2 * ricciLength g x := by
  have hc := (Local.of_radius H.ambient.data).patch.chart
  have hskew : PairSkew (array g x) :=
    ⟨fun _ _ _ _ => Chart.curvatureValue_swap_first _ _ _ _ _ _,
      fun _ _ _ _ => hc.curvatureValue_swap_last (mem_univ x) _ _ _ _⟩
  have he (v w : Ambient) :
      ricci (field g) x v w = ∑ i, curvatureValue (field g) x
        (frame (g x) i) v (frame (g x) i) w := by
    let A := (field g x).comp (Chart.ricciEnd (field g) x v w)
    rw [hc.ricci_eq_sum (mem_univ x) (RicciCoordinates.basis 3),
      RicciCoordinates.field,RicciCoordinates.gram_form]
    simp only [RicciCoordinates.basis_apply]
    exact (frame_form (H.ambient.data.positive x) A).symm
  have he' : blockNorm (spatialRicci (array g x)) = ricciLength g x := by
    simp only [blockNorm,spatialRicci,Matrix.of_apply,array,ricciLength,Continuity.norm₂,he]
  exact (RicciNorm.compare hskew).2.trans_eq (by rw [he'])

omit H in
private theorem expand {g : Field} (x u v z r : Ambient) (hp : (g x).PosDef) :
    let a := fun t i => form (g x) t (frame (g x) i)
    curvatureValue (field g) x u v z r =
      ∑ i, ∑ j, ∑ l, ∑ m, array g x i j l m * (a u i * (a v j * (a z l * a r m))) := by
  intro a
  let R := curvatureValue (field g) x
  let e := frame (g x)
  have he (t : Ambient) : ∑ i, a t i • e i = t := by
    simp only [a,e,form_symm (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian)
      t (frame (g x) _)]
    exact frame_resolution hp t
  have h₁ : R u v z r = ∑ i, a u i * R (e i) v z r := by
    conv_lhs => rw [← he u]
    simp only [R,curvatureValue,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]
  have h₂ (t) : R t v z r = ∑ j, a v j * R t (e j) z r := by
    conv_lhs => rw [← he v]
    simp only [R,curvatureValue,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]
  have h₃ (t s) : R t s z r = ∑ l, a z l * R t s (e l) r := by
    conv_lhs => rw [← he z]
    simp only [R,curvatureValue,map_sum,map_smul,smul_eq_mul]
  have h₄ (t s b) : R t s b r = ∑ m, a r m * R t s b (e m) := by
    conv_lhs => rw [← he r]
    simp only [R,curvatureValue,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]
  refine h₁.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [h₂,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h₃,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h₄,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change _ = R (e i) (e j) (e l) (e m) * _
  ring

theorem insert_le (x u v z r : Ambient) :
    |curvatureValue (field g) x u v z r| ≤ spatialNorm (array g x) *
      (length (g x) u * (length (g x) v * (length (g x) z * length (g x) r))) := by
  let a := fun t i => form (g x) t (frame (g x) i)
  let A := fun i : Spatial × Spatial × Spatial × Spatial =>
    array g x i.1 i.2.1 i.2.2.1 i.2.2.2
  let B := fun i : Spatial × Spatial × Spatial × Spatial =>
    a u i.1 * (a v i.2.1 * (a z i.2.2.1 * a r i.2.2.2))
  have hp := H.ambient.data.positive x
  have hsq : (∑ i, B i ^ 2) =
      (length (g x) u * (length (g x) v * (length (g x) z * length (g x) r)))^2 := by
    simp only [B,Fintype.sum_prod_type,mul_pow,← Finset.mul_sum,← Finset.sum_mul,a,frame_sq hp]
  have hlen (t : Ambient) : 0 ≤ length (g x) t := Real.sqrt_nonneg _
  have hh := array_cauchy A B
  rw [hsq,Real.sqrt_sq (mul_nonneg (hlen u) (mul_nonneg (hlen v)
    (mul_nonneg (hlen z) (hlen r))))] at hh
  rw [expand x u v z r hp]
  simpa only [A,B,a,Fintype.sum_prod_type,spatialNorm] using hh

end Bounds

theorem curvature_le {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field}
    (H : Datum τ CL ε g k F) (x u v z r : Ambient) :
    |curvatureValue (field g) x u v z r| ≤ 2 * ricciLength g x *
      length (g x) u * length (g x) v * length (g x) z * length (g x) r := by
  refine (Bounds.insert_le H x u v z r).trans ?_
  rw [mul_assoc (2 * _ * _ * _),mul_assoc (2 * _ * _),mul_assoc (2 * _)]
  exact mul_le_mul_of_nonneg_right (Bounds.array_bound H x)
    (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))

end Curvature.Initial.ForcedStrip.FirstTheta
