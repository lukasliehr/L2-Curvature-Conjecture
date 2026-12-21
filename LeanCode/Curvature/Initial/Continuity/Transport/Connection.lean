import Curvature.Initial.Continuity.Transport.Derivatives

/-!
# Transport of the Cartesian graph equation

For Lemma 53.30 (`st:fd067-2:transport`), use the metric connection
pullback under a constant orthogonal linear change. The coefficient
contracted against the conormal hence changes by the same two-slot
rule as the spatial Hessian.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity.Transport
open Parabolic
open Parabolic.Graph (Field Label Plane Ambient spatial slope hessian rhs Φ q X)
open Sobolev (Domain axis)
open RicciCoordinates (Mat form field grad)
open Rotation (block block_apply block_orthogonal)
open Local (rotate)

local notation "op" => euclideanOperator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

variable {s : ℝ} {J : Set ℝ} {f : Label → ℝ} {g k : Field} {P : Mat 2} {R : ℝ}

private theorem connection (h : Graph.Data R g k) (x v w : Ambient) :
    Graph.connection (g x) (grad g x) v w = Chart.christoffel (field g) x v w :=
  Graph.connection_eq_christoffel
    ⟨isOpen_univ,h.metric.contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),
      fun y _ => h.metric_symm y,fun y _ => (h.positive y).det_pos.ne'⟩
      h.metric.contDiffOn (mem_univ _) _ _

private theorem sum_pair (Q : Mat 2) (V : Fin 2 → Ambient) (i j : Fin 2)
    (L : Ambient →L[ℝ] Ambient →L[ℝ] Ambient) (z : Ambient) :
    ⟪z,L (∑ k, Q k i • V k) (∑ l, Q l j • V l)⟫ =
      ∑ k, ∑ l, Q k i * (Q l j * ⟪z,L (V k) (V l)⟫) := by
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,inner_sum,
    real_inner_smul_right,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable (hp : Pᵀ * P = 1) (h : Graph.Data R g k)
include hp h

theorem coefficient (x : Ambient) (p : Plane) :
    Graph.C (rotate (block P) g x) (grad (rotate (block P) g) x) (op Pᵀ p) =
      Pᵀ * Graph.C (g (op (block P) x)) (grad g (op (block P) x)) p * P := by
  ext i j
  rw [product_entry]
  simp only [Graph.C,Matrix.of_apply,connection h,connection (Rotation.data (block_orthogonal hp) h)]
  rw [← inner_map (block_orthogonal hp),conormal hp,
    Rotation.christoffel (block_orthogonal hp) h.metric h.positive,tangent hp,tangent hp]
  exact sum_pair P (X p) i j _ _

theorem source (x : Ambient) (p : Plane) :
    Graph.B (rotate (block P) g x) (grad (rotate (block P) g) x) (rotate (block P) k x)
      (op Pᵀ p) = Graph.B (g (op (block P) x)) (grad g (op (block P) x))
        (k (op (block P) x)) p := by
  rw [Graph.B,Graph.B,coefficient hp h,Local.form_rotate]
  unfold rotate
  rw [induced hp,contraction hp,scalar hp,normal hp]

theorem equation (hf : Graph.SpatialRegular J f) (hs : s ∈ J) (y : Plane) :
    rhs (rotate (block P) g) (rotate (block P) k) (height P f) (s,y) =
      rhs g k f (s,op P y) := by
  have he : op (block P) (Φ (height P f) (s,y)) = Φ f (s,op P y) :=
    block_apply P y (height P f (s,y))
  rw [Graph.rhs,Graph.rhs,second P hf hs,Graph.metric,Graph.metric,Graph.source,Graph.source,
    gradient P hf hs,source hp h,he]
  unfold rotate
  rw [he,induced hp,contraction hp]

end Curvature.Initial.Continuity.Transport
