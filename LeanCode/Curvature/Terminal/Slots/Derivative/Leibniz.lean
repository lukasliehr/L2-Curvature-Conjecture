import Curvature.Terminal.Slots.Derivative.Expression
import Curvature.Terminal.Slots.Derivative.Regular

/-!
# The ordered Leibniz rule on the spatial fields

For `init:slots` this identifies the derivative expressions with
the old-slot components, including all derivative positions inside
Ricci and second-form factors.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor Tensor.WeightedContractions
open Harmonic (X)
open DivCurl (Frame frame_nonempty)
open DivCurl.MaximalVacuum (slotEmbedding slot_arguments)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => Initial.basis

open Sequence.InitialHierarchy (regular_permute covAlong_permute ricci_regular form_regular)
open DivCurl.Recovery.Current (regular_traces covAlong_traces traces_ortho)

namespace Syntax

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    {g k : BilinearField S M} (hg : IsRiemannian S g)
    (hk : RegularOn b₀ ∞ (ofFormField k) univ) {p : M}
    {s w : ℕ}

attribute [local instance] tangent

local notation "d₀" => data hg hk.coarea

variable (b : Frame hg p) (Y : TangentField X M) {i : Spatial} (hY : Y p = b.val i)

include hY

theorem leaf_step (a : Factor) (J : Fin a.rank → Spatial) :
    components b.val 0 _ (covAlong b₀ hg.toSmoothMetric Y (a.value hg hk.coarea) p)
      (Fin.elim0,J) = value (d₀ b) (dLeaf a) (Fin.cons i J) := by
  rw [covAlong,← covariantDerivative_insert,hY,insert_basis]
  cases a with
  | g =>
    erw [Factor.value,covariantDerivative_metric,Pi.zero_apply,map_zero]
    rfl
  | k => erw [dLeaf,value_leaf,← Factor.J_zero]; rfl
  | R n => erw [dLeaf,value_leaf,← Factor.R_succ]; rfl
  | J n => erw [dLeaf,value_leaf,← Factor.J_succ]; rfl

theorem factors_step (l : List Factor) (J : Fin (arity l) → Spatial) :
    components b.val 0 _ (covAlong b₀ hg.toSmoothMetric Y (field hg hk l) p) (Fin.elim0,J) =
      value (d₀ b) (dProduct l) (Fin.cons i J) := by
  induction l with
  | nil =>
    change components b.val 0 0
      (covAlong b₀ hg.toSmoothMetric Y (Tensor.scalar X (fun _ => 1)) p) _ = _
    erw [covAlong_scalar hg.toSmoothMetric b₀ Y isOpen_univ (mem_univ p) contMDiffOn_const,
      scalar_component,Tensor.scalar,LinearEquiv.apply_symm_apply]
    simp only [Curvature.act,mvfderiv_const,zero_apply,dProduct,value_nil]
  | cons a l ih =>
    obtain ⟨⟨J,K⟩,rfl⟩ := (Fin.appendEquiv a.rank (arity l)).surjective J
    have he : field hg hk (a::l) = fun q =>
        Tensor.product (a.value hg hk.coarea q) (field hg hk l q) := rfl
    change components _ _ _ _ (Fin.elim0,Fin.append J K) =
      value _ _ (Fin.cons i (Fin.append J K))
    erw [he,covAlong_product hg.toSmoothMetric Y isOpen_univ (mem_univ p)
      (regular_atom hg hk a) (regular_factors hg hk l),map_add,Pi.add_apply,dProduct_cons]
    have h₀ : (Fin.elim0 : Fin (0+0) → Spatial) =
        Fin.append (Fin.elim0 : Fin 0 → Spatial) (Fin.elim0 : Fin 0 → Spatial) :=
      Subsingleton.elim _ _
    conv_lhs => rw [h₀]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact (product_components b.val
        (covAlong b₀ hg.toSmoothMetric Y (a.value hg hk.coarea) p)
        (field hg hk l p) Fin.elim0 Fin.elim0 J K).trans
          (congrArg₂ (· * ·) (leaf_step hg hk b Y hY a J) (factors_read hg hk b l K))
    · exact (product_components b.val (a.value hg hk.coarea p)
        (covAlong b₀ hg.toSmoothMetric Y (field hg hk l) p) Fin.elim0 Fin.elim0 J K).trans
          (congrArg₂ (· * ·) rfl (ih K))

theorem term_step (t : Term s w) (J : Fin s → Spatial) :
    components b.val 0 _ (covAlong b₀ hg.toSmoothMetric Y (t.value hg hk.coarea) p)
      (Fin.elim0,J) = value (d₀ b) (dTerm t) (Fin.cons i J) := by
  let G := fun q => permute t.layout (field hg hk t.factors q)
  have he : RegularOn b₀ ∞ G univ := regular_permute t.layout (regular_factors hg hk t.factors)
  let H := fun q => traces (hg.flat q) s t.pairs (G q)
  have hh : RegularOn b₀ ∞ H univ := regular_traces hg.toSmoothMetric he
  change components b.val 0 _ (covAlong b₀ hg.toSmoothMetric Y (t.coefficient • H) p)
    (Fin.elim0,J) = _
  rw [covAlong_const_smul hg.toSmoothMetric Y isOpen_univ (mem_univ p) hh,
    map_smul,Pi.smul_apply,smul_eq_mul,dTerm_value]
  unfold H
  rw [covAlong_traces hg.toSmoothMetric Y isOpen_univ (mem_univ p) he]
  unfold G
  rw [covAlong_permute hg Y t.layout (regular_factors hg hk t.factors),
    traces_ortho (hg.flat p) (hg.symm p) b.val (fun a l => b.property a l)]
  refine congrArg (t.coefficient * ·) (Finset.sum_congr rfl fun P _ => ?_)
  rw [permute_components]
  exact factors_step hg hk b Y hY _ _

theorem expression_step (e : Expression s w) (J : Fin s → Spatial) :
    components b.val 0 _ (covAlong b₀ hg.toSmoothMetric Y (e.value hg hk.coarea) p)
      (Fin.elim0,J) = value (d₀ b) (derivative e) (Fin.cons i J) := by
  induction e with
  | nil =>
    have he := covAlong_const_smul hg.toSmoothMetric Y isOpen_univ (mem_univ p)
      (regular_expr hg hk ([] : Expression s w)) 0
    rw [zero_smul,zero_smul] at he
    rw [Expression.value_nil,he,map_zero]
    rfl
  | cons t e ih =>
    rw [Expression.value_cons,covAlong_add hg.toSmoothMetric Y isOpen_univ (mem_univ p)
      (regular_term hg hk t) (regular_expr hg hk e),map_add,Pi.add_apply,
      derivative_cons,term_step hg hk b Y hY,ih]

omit hY in
theorem derivative_value (e : Expression s w) (i : Spatial) (J : Fin s → Spatial) :
    components b.val 0 _ (covariantDerivative b₀ hg.toSmoothMetric (e.value hg hk.coarea) p)
        (Fin.elim0,Fin.cons i J) =
      value (d₀ b) (derivative e) (Fin.cons i J) := by
  classical
  let Y : TangentField X M := Function.update (0 : TangentField X M) p (b.val i)
  have h : Y p = b.val i := Function.update_self ..
  have H := expression_step hg hk b Y h e J
  rw [covAlong,h,← covariantDerivative_insert,insert_basis] at H
  exact H

end Syntax
end Curvature.Terminal.Slots
