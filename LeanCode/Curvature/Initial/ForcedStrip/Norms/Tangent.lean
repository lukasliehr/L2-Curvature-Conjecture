import Curvature.Initial.ForcedStrip.Norms.Basic
import Curvature.Initial.ForcedStrip.Geometry.Tangent

/-!
# Ambient extension of a tangential tensor

Item (S4) of `st:initial-angular:setting`. In chart coordinates the
inclusion is the derivative of the graph map. To evaluate an intrinsic
covector on an ambient vector, first project and then recover its
horizontal components. The same maps recover the original tensor at
every rank, including the empty tensor powers.
-/

open Filter MeasureTheory Matrix Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Kronecker
noncomputable section

namespace Curvature.Initial.ForcedStrip.Norms
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Sobolev (axis)
open Tensor (powerMatrix powerMatrix_mul powerMatrix_one)
variable {r t : ℕ}

abbrev IntrinsicSlot (r t : ℕ) := (Fin r → Fin 2) × (Fin t → Fin 2)
abbrev Intrinsic (r t : ℕ) := EuclideanSpace ℝ (IntrinsicSlot r t)

variable (F : Phase) (g : Field) (w : Sphere) (s : ℝ) (y : Plane)

def inclusion : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j => F.push w s y (axis j) i

def recover : Ambient →L[ℝ] Plane :=
  let x := F.X w (s,y)
  let N := F.N g w x
  (Parabolic.Graph.horizontal ∘L euclideanOperator (F.Q w)ᵀ).comp
    (ContinuousLinearMap.id ℝ Ambient - ((RicciCoordinates.form (g x)).flip N).smulRight N)

theorem recover_apply (v : Ambient) :
    recover F g w s y v = F.foot w (F.projection g w (F.X w (s,y)) v) := rfl

def projection : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j => recover F g w s y (axis j) i

def extendTangent (u : Intrinsic r t) : AmbientTensor r t :=
  WithLp.toLp 2 ((powerMatrix r (inclusion F w s y) ⊗ₖ powerMatrix t (projection F g w s y)ᵀ)
    *ᵥ u.ofLp)

def restrictTangent (u : AmbientTensor r t) : Intrinsic r t :=
  WithLp.toLp 2 ((powerMatrix r (projection F g w s y) ⊗ₖ powerMatrix t (inclusion F w s y)ᵀ)
    *ᵥ u.ofLp)

theorem projection_inclusion (h : S2 F) (hp : ∀ x, (g x).PosDef) (hs : s ∈ times 2) :
    projection F g w s y * inclusion F w s y = 1 := by
  ext i j
  let L : Ambient →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (recover F g w s y)
  let v := F.push w s y (axis j)
  have he := congrArg L (Sobolev.sum_coord_axis v)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  have hh : L v = axis j i := by
    change recover F g w s y v i = _
    rw [recover_apply,F.projection_fixed w hp h (F.mem w ⟨hs,mem_univ _⟩) v
      (F.push_du w h hs y (axis j))]
    exact congrArg (fun z : Plane => z i) (F.foot_push w hs y (axis j))
  rw [Matrix.mul_apply,Matrix.one_apply]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => mul_comm _ _) ?_
  exact he.trans (hh.trans (by simp [axis]))

theorem restrict_extend (h : S2 F) (hp : ∀ x, (g x).PosDef) (hs : s ∈ times 2)
    (u : Intrinsic r t) : restrictTangent F g w s y (extendTangent F g w s y u) = u := by
  rw [restrictTangent,extendTangent,WithLp.ofLp_toLp,mulVec_mulVec,← mul_kronecker_mul,
    ← powerMatrix_mul,← powerMatrix_mul,← Matrix.transpose_mul,projection_inclusion F g w s y h hp hs,
    transpose_one,powerMatrix_one,powerMatrix_one,one_kronecker_one,one_mulVec,WithLp.toLp_ofLp]

end Curvature.Initial.ForcedStrip.Norms
