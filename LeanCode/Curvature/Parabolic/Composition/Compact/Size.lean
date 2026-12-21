import Curvature.Sobolev.Product.Recurrence

/-!
# Scalar derivatives of Schwartz jets in the plane

For the order-four substitution estimate we retain one identity
slot and two spatial derivative slots in each Sobolev norm. The
first derivative of any component of the input is bounded at
order three by the order-four norm of the full input.
-/

open Set Filter MeasureTheory
open scoped ENNReal Real InnerProductSpace SchwartzMap LineDeriv
noncomputable section

namespace Curvature.Parabolic.Composition.Compact

open Sobolev (Domain axis)
open Sobolev.Product (size size_nonneg size_mono size_zero size_succ_sq jet dot c c_nonneg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} {M : ℝ}

theorem size_add (k : ℕ) (u v : 𝓢(Domain 2,E)) :
    size k (u + v) ≤ size k u + size k v := by
  rw [size,map_add]
  exact norm_add_le _ _

theorem size_smul (k : ℕ) (a : ℝ) (u : 𝓢(Domain 2,E)) :
    size k (a • u) = ‖a‖ * size k u := by
  rw [size,map_smul,norm_smul]
  rfl

theorem size_three (v : Fin 3 → 𝓢(Domain 2,E)) (h : ∀ a, size k (v a) ≤ M) :
    size k (∑ a, v a) ≤ 3 * M := by
  rw [size,map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => h a).trans_eq ?_)
  simp

theorem size_succ (u : 𝓢(Domain 2,E)) (h : size k u ≤ M)
    (hd : ∀ i, size k (jet u (some i)) ≤ M) : size (k+1) u ≤ 3 * M := by
  have hh (i : Option (Fin 2)) : size k (jet u i) ≤ M := by
    cases i
    · exact h
    · exact hd _
  have hm := (size_nonneg _ _).trans h
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_succ_sq]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (size_nonneg _ _) (hh i) 2).trans ?_
  simp
  nlinarith [sq_nonneg M]

theorem size_jet (k : ℕ) (u : 𝓢(Domain 2,E)) (i : Fin 2) :
    size k (jet u (some i)) ≤ size (k+1) u := by
  apply le_of_sq_le_sq _ (size_nonneg _ _)
  rw [size_succ_sq]
  exact Finset.single_le_sum (f := fun a => size k (jet u a) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem size_pointwise {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (u : 𝓢(Domain 2,E)) (v : 𝓢(Domain 2,F))
    (hm : 0 ≤ M) (h : ∀ y, ‖u y‖ ≤ M * ‖v y‖) : size 0 u ≤ M * size 0 v := by
  rw [size_zero,size_zero]
  have he : eLpNorm u 2 volume ≤ ENNReal.ofReal M * eLpNorm v 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall h) _
  have hf := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := M)) (v.memLp 2 volume).2
  exact (ENNReal.toReal_mono hf.ne he).trans_eq
    (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hm])

def component (a : Fin 3) :
    𝓢(Domain 2, Domain 3) →L[ℝ] 𝓢(Domain 2, ℝ) :=
  SchwartzMap.postcompCLM (EuclideanSpace.proj a)

theorem component_jet (a : Fin 3) (q : 𝓢(Domain 2,Domain 3)) (i : Option (Fin 2)) :
    jet (component a q) i = component a (jet q i) := by
  cases i with
  | none => rfl
  | some i =>
    ext x : 1
    let L : Domain 3 →L[ℝ] ℝ := EuclideanSpace.proj a
    change (∂_{axis i} (component a q)) x = L ((∂_{axis i} q) x)
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (L ∘ q) x (axis i) = _
    rw [(L.hasFDerivAt.comp x q.differentiableAt.hasFDerivAt).fderiv]
    rfl

theorem size_component (a : Fin 3) (k : ℕ) (q : 𝓢(Domain 2,Domain 3)) :
    size k (component a q) ≤ size k q := by
  induction k generalizing q with
  | zero =>
    simpa only [one_mul] using size_pointwise (component a q) q zero_le_one
      (fun y => (PiLp.norm_apply_le (q y) a).trans (one_mul _).symm.le)
  | succ k ih =>
    apply le_of_sq_le_sq _ (size_nonneg _ _)
    rw [size_succ_sq, size_succ_sq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [component_jet]
    exact pow_le_pow_left₀ (size_nonneg _ _) (ih _) 2

def dq (i : Fin 2) (a : Fin 3) (q : 𝓢(Domain 2,Domain 3)) := component a (jet q (some i))

theorem dq_apply (i : Fin 2) (a : Fin 3) (q : 𝓢(Domain 2,Domain 3)) (y : Domain 2) :
    dq i a q y = fderiv ℝ q y (axis i) a := by
  change (∂_{axis i} q) y a = _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]

theorem dq_sub (i : Fin 2) (a : Fin 3) (q p : 𝓢(Domain 2,Domain 3)) :
    dq i a (q-p) = dq i a q - dq i a p := by
  exact (congrArg (component a) (map_sub (LineDeriv.lineDerivOpCLM ℝ _ (axis i)) q p)).trans
    (map_sub (component a) _ _)

theorem size_dq (i : Fin 2) (a : Fin 3) (q : 𝓢(Domain 2,Domain 3)) :
    size 3 (dq i a q) ≤ size 4 q :=
  (size_component a 3 _).trans (size_jet 3 q i)

/-- A single product constant works at all the lower orders. -/
def B := 1 + 8 * c 2

theorem one_le_B : 1 ≤ B := le_add_of_nonneg_right (mul_nonneg (by norm_num) (c_nonneg _))

theorem size_dot (hk : k ≤ 3) (u v : 𝓢(Domain 2,ℝ)) :
    size k (dot u v) ≤ B * size k u * size 3 v := by
  refine (Sobolev.Product.coarse le_rfl hk le_rfl u v).trans ?_
  gcongr
  · exact size_nonneg _ _
  · exact size_nonneg _ _
  exact (mul_le_mul_of_nonneg_right (show (2:ℝ)^k ≤ 8 by
    simpa only [show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (c_nonneg 2)).trans
      (le_add_of_nonneg_left zero_le_one)

end Curvature.Parabolic.Composition.Compact
