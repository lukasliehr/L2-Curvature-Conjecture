import Curvature.Optical.Hodge.Operators.Contraction

/-!
# The two differential expressions in moving coordinates

Definition `st:hodge:operators`. The two entries have independent
arguments. In each covariant slot the connection is subtracted. Its
trace in the first entry and the symmetric trace-free projection in
the second are taken in the orthonormal basis.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Hodge (Components)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 500000

variable (L : Coordinates)

def tensorGrad (H : X → stf ℂ) (x : X) (i : Fin 2) : Hodge.Components ℂ 2 :=
  fderiv ℝ (fun y => (H y).val) x (L.e x i) -
    Components.action (L.omega x (L.e x i)) (H x).val

def covectorGrad (v : X → Covector) (x : X) (i j : Fin 2) : ℂ :=
  fderiv ℝ v x (L.e x i) j - ∑ a, L.omega x (L.e x i) a j • v x a

def D₂ (H : X → stf ℂ) (x : X) : Covector :=
  WithLp.toLp 2 fun j => ∑ i, tensorGrad L H x i ![i,j]

def covectorMatrix (v : X → Covector) (x : X) : Hodge.Components ℂ 2 :=
  WithLp.toLp 2 fun w => covectorGrad L v x (w 0) (w 1)

def D₂Star (v : X → Covector) (x : X) : stf ℂ :=
  -⟨_,stfProject_mem ℂ (covectorMatrix L v x)⟩

theorem D₂_apply (H : X → stf ℂ) (x : X) (j : Fin 2) :
    D₂ L H x j = ∑ i, tensorGrad L H x i ![i,j] := rfl

theorem D₂Star_apply (v : X → Covector) (x : X) (i j : Fin 2) :
    (D₂Star L v x).val ![i,j] = -((covectorGrad L v x i j + covectorGrad L v x j i -
      (if i = j then ∑ a, covectorGrad L v x a a else 0)) / 2) := rfl

theorem action_spin (x : X) (i : Fin 2) (u : Hodge.Components ℂ 2) :
    Components.action (L.omega x (L.e x i)) u = spin L x i • Components.action turn u := by
  apply PiLp.ext
  intro w
  simp only [Components.action_apply,PiLp.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [omega_eq L,mul_smul,spin]

variable {u : X → W₂} {x : X}

theorem grad₂_tensor (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    (block₂.grad L u x i).ofLp.1.val = tensorGrad L (fun y => (u y).ofLp.1) x i := by
  let T : W₂ →L[ℝ] Hodge.Components ℂ 2 :=
    ((stf ℂ).subtypeL.comp (WithLp.fstL 2 ℂ _ _)).restrictScalars ℝ
  change T (block₂.grad L u x i) = fderiv ℝ (T ∘ u) x (L.e x i) -
    Components.action (L.omega x (L.e x i)) (u x).ofLp.1.val
  rw [Block.grad_apply,map_add,map_smul,fderiv_comp _ T.differentiableAt hu,
    T.fderiv,ContinuousLinearMap.comp_apply,action_spin]
  change _ + spin L x i • (turnTensor (u x).ofLp.1).val = _
  rw [turnTensor_apply,smul_neg,sub_eq_add_neg]

theorem grad₂_covector (hu : DifferentiableAt ℝ u x) (i j : Fin 2) :
    (block₂.grad L u x i).ofLp.2 j = covectorGrad L (fun y => (u y).ofLp.2) x i j := by
  let T : W₂ →L[ℝ] Covector := (WithLp.sndL 2 ℂ _ _).restrictScalars ℝ
  change T (block₂.grad L u x i) j = fderiv ℝ (T ∘ u) x (L.e x i) j -
    ∑ a, L.omega x (L.e x i) a j • (u x).ofLp.2 a
  rw [Block.grad_apply,map_add,map_smul,fderiv_comp _ T.differentiableAt hu,
    T.fderiv,ContinuousLinearMap.comp_apply,PiLp.add_apply,PiLp.smul_apply]
  change _ + spin L x i • turnCovector (u x).ofLp.2 j = _
  rw [turnCovector_apply,smul_neg,Finset.smul_sum,sub_eq_add_neg]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by rw [omega_eq L,mul_smul,spin]

theorem block₂_expr (hu : DifferentiableAt ℝ u x) :
    block₂.expr L u x = (√2 : ℝ) • (WithLp.toLp 2
      (D₂Star L (fun y => (u y).ofLp.2) x,D₂ L (fun y => (u y).ofLp.1) x) : W₂) := by
  rw [block₂_expr_rows]
  apply congrArg ((√2 : ℝ) • ·)
  apply congrArg (WithLp.toLp 2)
  refine Prod.ext ?_ ?_ <;> dsimp only
  · apply Subtype.ext
    apply PiLp.ext
    intro w
    have hw : w = ![w 0,w 1] := by funext a; fin_cases a <;> rfl
    rw [hw,div₂Star_apply,D₂Star_apply]
    simp only [grad₂_covector L hu]
  · apply PiLp.ext
    intro j
    rw [div₂_apply,D₂_apply]
    simp only [grad₂_tensor L hu]

end Curvature.Optical.Massive
