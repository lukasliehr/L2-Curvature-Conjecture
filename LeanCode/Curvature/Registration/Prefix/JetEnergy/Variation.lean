import Curvature.Registration.Prefix.Jets.Norms
import Curvature.ScalarRegion.ConnectionProducts.Action
import Curvature.ScalarRegion.ConnectionProducts.Hessian
import Curvature.DivCurl.Notation.Components

/-!
# The next ambient derivative in the Coulomb frame

For `jet:energy`, display the new index, then take the joint
Euclidean norm over that index and all previous slots. The connection
acts on exactly the four curvature slots and q derivative slots.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Registration.UnitSlab

open Tensor
open ScalarRegion.ConnectionProducts
open ScalarRegion (partialLength derivativeLength)
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)

private theorem stacked {V : Type*} [NormedAddCommGroup V] (f g : Slot → V) :
    √(∑ i, ‖f i + g i‖ ^ 2) ≤ √(∑ i, ‖f i‖ ^ 2) + √(∑ i, ‖g i‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 f) (WithLp.toLp 2 g)
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2] at h
  exact h

private theorem action_block {n : ℕ} (U : Slot → Connection.Mat) (z : Entries Slot 0 n) :
    √(∑ i, ‖curvatureAction (U i) z‖ ^ 2) ≤
      (n:ℝ) * √(∑ i, ‖U i‖ ^ 2) * ‖z‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [zero_add] using action_norm (U i) z) _

variable (R : UnitSlab true) (q : ℕ) (p : R.M)

theorem jet_norm : ‖array R.C (R.W q) p‖ = Regional.length R (R.W q) p := by
  rw [← R.w_length,← Real.sqrt_sq (norm_nonneg _),norm_sq,
    Fintype.sum_subsingleton _ Fin.elim0]
  simp only [W,jet_component]
  rfl

theorem derivative_norm :
    √(∑ a, ‖dz R.C a (R.W q) p‖ ^ 2) = partialLength R.C (R.w q) p := by
  simp only [norm_sq,Fintype.sum_subsingleton _ Fin.elim0,dz,matrixD,Matrix.of_apply,W,jet_component]
  rw [Finset.sum_comm]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ => Fin.sum_univ_succ _)

theorem time_norm :
    ‖dz R.C 0 (R.W q) p‖ ≤ partialLength R.C (R.w q) p := by
  rw [← R.derivative_norm,← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun a => ‖dz R.C a (R.W q) p‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

theorem connection_norm :
    √(∑ a, ‖R.C.A a p‖^2) = R.arrayLength R.C.A p := by
  simp only [frobenius_norm_sq]
  rfl

theorem connection_one (a : Slot) : ‖R.C.A a p‖ ≤ R.arrayLength R.C.A p := by
  rw [← R.connection_norm,← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖R.C.A i p‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

theorem derivative_le :
    Regional.length R (R.W (q+1)) p ≤ partialLength R.C (R.w q) p +
      ((4+q : ℕ) : ℝ) * R.arrayLength R.C.A p * Regional.length R (R.W q) p := by
  let Z := R.W q
  have hs := Cartan.curvature_smooth R.C.atlas R.C.metric.toSmoothMetric (b₄).toBasis univ q
  have he (a : Slot) :
      ‖dz R.C a Z p + curvatureAction (R.C.A a p) (array R.C Z p)‖^2 =
        ∑ J : Fin (4+q) → Slot, R.w (q+1) (Fin.cons a J) p ^ 2 := by
    rw [← first_slots R.C (b₄).toBasis hs (mem_univ p) a,norm_sq,
      Fintype.sum_subsingleton _ Fin.elim0]
    simp only [ScalarRegion.ConnectionProducts.w,head,Matrix.of_apply,
      derivative_jet R.C.atlas R.C.metric.toSmoothMetric (b₄).toBasis q,jet_component]
    rfl
  have h := (stacked (fun a => dz R.C a Z p)
    (fun a => curvatureAction (R.C.A a p) (array R.C Z p))).trans
      (add_le_add le_rfl (action_block (fun a => R.C.A a p) (array R.C Z p)))
  simp only [he,Z,R.derivative_norm,R.connection_norm,R.jet_norm] at h
  rw [← R.w_length,ScalarRegion.arrayLength]
  erw [DivCurl.sum_tuples_succ (n := 4+q) (fun J => R.w (q+1) J p ^ 2)]
  exact h

theorem partial_continuous : Continuous (partialLength R.C (R.w q)) := by
  unfold partialLength derivativeLength
  refine (continuous_finsetSum _ fun J _ => Continuous.add ?_ (continuous_finsetSum _ fun i _ => ?_)).sqrt
  · exact ((R.w_smooth q J).directional (R.C.smooth 0)).mdifferentiable.continuous.pow _
  · exact ((R.w_smooth q J).directional (R.C.smooth i.succ)).mdifferentiable.continuous.pow _

theorem length_continuous : Continuous (Regional.length R (R.W q)) := by
  change Continuous (fun p => Regional.length R (R.W q) p)
  simp_rw [← R.w_length]
  exact (continuous_finsetSum _ fun i _ =>
    ((R.w_smooth q i).mdifferentiable.continuous.pow 2)).sqrt

end Curvature.Registration.UnitSlab
