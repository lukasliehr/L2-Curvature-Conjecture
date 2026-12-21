import Curvature.Sequence.Bundle.Basic

/-!
# Linearity in each field of the induced bundle derivative

For `st:sequence:bundle-setting` (2) the derivative of a multiplier
occurs once in the section derivative and once in the correction
for the affected slot. The two Leibniz terms cancel. Linearity in
the new leading direction follows from fibrewise linearity alone.
-/

open Filter Module Set IsManifold Bundle FiberBundle Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Sequence.Bundle

variable {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V]
local notation "I" => 𝓘(ℝ,E)
variable {i : ℕ} {p : M} {O : Set M} {g : BilinearField 𝓘(ℝ,E) M}
    {U : Field E V i} {Y : Fin i → Vector E M} {X Z : Vector E M} {f : M → ℝ}

theorem update_at (Y : Fin i → Vector E M) (j : Fin i) (X : Vector E M) (p : M) :
    (fun k => update Y j X k p) = update (fun k => Y k p) j (X p) := by
  funext k
  by_cases hk : k = j
  · subst k
    rw [update_self,update_self]
  · rw [update_of_ne hk,update_of_ne hk]

theorem eval_add (U : Field E V i) (Y : Fin i → Vector E M) (j : Fin i) (X Z : Vector E M) :
    eval U (update Y j (X+Z)) = eval U (update Y j X) + eval U (update Y j Z) := by
  funext p
  simp only [eval,update_at,Pi.add_apply,MultilinearMap.map_update_add]

theorem eval_smul (U : Field E V i) (Y : Fin i → Vector E M) (j : Fin i)
    (f : M → ℝ) (X : Vector E M) :
    eval U (update Y j (f • X)) = f • eval U (update Y j X) := by
  funext p
  simp only [eval,update_at,Pi.smul_apply',MultilinearMap.map_update_smul]

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem smooth_update (hY : ∀ j, ContMDiffOn I (I).tangent ∞ (T% (Y j)) O)
    (j : Fin i) (hX : ContMDiffOn I (I).tangent ∞ (T% X) O) :
    ∀ k, ContMDiffOn I (I).tangent ∞ (T% (update Y j X k)) O := by
  intro k
  by_cases hk : k = j
  · subst k
    rw [update_self]
    exact hX
  · rw [update_of_ne hk]
    exact hY k

variable [FiniteDimensional ℝ E]
variable
    (hg : SmoothMetric 𝓘(ℝ,E) g) (D : CovariantDerivative 𝓘(ℝ,E) A V)

theorem rate_add_left (U : Field E V i) (p : M) (u v : TangentSpace I p)
    (Y : Fin i → Vector E M) :
    rate hg D U p (u+v) Y = rate hg D U p u Y + rate hg D U p v Y := by
  simp only [rate,map_add,MultilinearMap.map_update_add,Finset.sum_add_distrib]
  abel

theorem rate_smul_left (U : Field E V i) (p : M) (c : ℝ) (u : TangentSpace I p)
    (Y : Fin i → Vector E M) :
    rate hg D U p (c • u) Y = c • rate hg D U p u Y := by
  simp only [rate,map_smul,MultilinearMap.map_update_smul,smul_sub,Finset.smul_sum]

private def term (hg : SmoothMetric I g) (U : Field E V i) (p : M) (u : TangentSpace I p)
    (Y : Fin i → Vector E M) (k : Fin i) : V p :=
  U p (update (fun j => Y j p) k (hg.vectorDerivative (Y k) p u))

private theorem term_add (U : Field E V i) (u : TangentSpace I p)
    (Y : Fin i → Vector E M) (j k : Fin i)
    (hX : MDifferentiableAt I (I).tangent (T% X) p)
    (hZ : MDifferentiableAt I (I).tangent (T% Z) p) :
    term hg U p u (update Y j (X+Z)) k =
      term hg U p u (update Y j X) k + term hg U p u (update Y j Z) k := by
  simp only [term,update_at]
  by_cases hh : k = j
  · subst k
    simp only [update_self,update_idem,Current.tangent_add hg hX hZ,
      MultilinearMap.map_update_add]
  · simp only [update_of_ne hh,update_comm (Ne.symm hh),Pi.add_apply,MultilinearMap.map_update_add]

private theorem term_smul (U : Field E V i) (u : TangentSpace I p)
    (Y : Fin i → Vector E M) (j k : Fin i)
    (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f p)
    (hX : MDifferentiableAt I (I).tangent (T% X) p) :
    term hg U p u (update Y j (f • X)) k =
      f p • term hg U p u (update Y j X) k +
      if k = j then mvfderiv I f p u • eval U (update Y j X) p else 0 := by
  simp only [term,eval,update_at]
  by_cases hh : k = j
  · subst k
    simp only [update_self,update_idem,Current.tangent_leibniz hg hf hX,
      MultilinearMap.map_update_add,MultilinearMap.map_update_smul,if_true]
  · simp only [update_of_ne hh,update_comm (Ne.symm hh),Pi.smul_apply',
      MultilinearMap.map_update_smul,if_neg hh,add_zero]

variable [VectorBundle ℝ A V]

theorem rate_add (hU : Regular A ∞ O U) (ho : IsOpen O) (hp : p ∈ O) (u : TangentSpace I p)
    (hY : ∀ j, ContMDiffOn I (I).tangent ∞ (T% (Y j)) O)
    (j : Fin i) (hX : ContMDiffOn I (I).tangent ∞ (T% X) O)
    (hZ : ContMDiffOn I (I).tangent ∞ (T% Z) O) :
    rate hg D U p u (update Y j (X+Z)) =
      rate hg D U p u (update Y j X) + rate hg D U p u (update Y j Z) := by
  have hx := ((hU O Subset.rfl ho _ (smooth_update hY j hX)).contMDiffAt
    (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have hz := ((hU O Subset.rfl ho _ (smooth_update hY j hZ)).contMDiffAt
    (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have he (k) := term_add hg U u Y j k
    ((hX.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hZ.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  unfold term at he
  unfold rate
  rw [eval_add,D.isCovariantDerivativeOnUniv.add hx hz,add_apply,
    Finset.sum_congr rfl (fun k _ => he k),Finset.sum_add_distrib]
  abel

theorem rate_smul (hU : Regular A ∞ O U) (ho : IsOpen O) (hp : p ∈ O) (u : TangentSpace I p)
    (hY : ∀ j, ContMDiffOn I (I).tangent ∞ (T% (Y j)) O)
    (j : Fin i) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f O)
    (hX : ContMDiffOn I (I).tangent ∞ (T% X) O) :
    rate hg D U p u (update Y j (f • X)) =
      f p • rate hg D U p u (update Y j X) := by
  have hx := ((hU O Subset.rfl ho _ (smooth_update hY j hX)).contMDiffAt
    (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have hf' := (hf.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have he (k) := term_smul hg U u Y j k hf'
    ((hX.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  unfold term at he
  unfold rate
  rw [eval_smul,D.isCovariantDerivativeOnUniv.leibniz hx hf',add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,Finset.sum_congr rfl (fun k _ => he k),
    Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),
    ← Finset.smul_sum,smul_sub]
  abel

end Curvature.Sequence.Bundle
