import Curvature.Connection.Equations.LapseValues
import Curvature.Connection.Identities.Vacuum
import Curvature.Recovery.CapProducts.ConnectionSources
import Curvature.Recovery.TimeWord.Single

/-!
# The potential equations and their time derivative

Lemma `st:fd177-1:potential-sources`. The normal derivative of `-ΔB = curl A` gives the equation
for `V = TB`. The commutator of `T` with the curl is the signed time bracket and the commutator of
`T` with the leaf Laplacian is `st:connection:T-Delta-lemma`. All terms of
`-ΔV - curl (TA)` are products of a connection entry with an entry of `TA`, `dA`, `df` or `dV`, or
of three connection entries. An entry has at most 119 such products.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Pointwise Topology
noncomputable section

namespace Curvature.Recovery.CapProducts

open Connection (D Setting operatorComm sign)
open Strategy (Pair)
open WeylArray (epsilon)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) (B : Cartan.Potential I M)

local notation "𝓔" => entries I (slabFrame C)

/-- The families `U_0 (TA)`, `U_0 (dA,df,dV)` and `U_0 U_0 U_0`. -/
def potentialSource : Set (M → ℝ) :=
  𝓔 0 (connectionArray C B) * 𝓔 0 (spaceRate C) ∪
    𝓔 0 (connectionArray C B) *
      (𝓔 1 (spaceArray C) ∪ 𝓔 1 (gradArray C B) ∪ 𝓔 1 (rateArray C B)) ∪
    𝓔 0 (connectionArray C B) * 𝓔 0 (connectionArray C B) * 𝓔 0 (connectionArray C B)

/-- The sum of the absolute values of the alternating symbol over two indices is two. -/
theorem epsilon_sum (i : Fin 3) : ∑ m, ∑ l, |epsilon i m l| = 2 := by
  fin_cases i <;> simp [Fin.sum_univ_three,epsilon,barL,barR] <;> norm_num

variable {C B} in
/-- The potential equation for the independent lowered entries. -/
theorem lowered_poisson
    (h : ∀ (i : Fin 3) (α β : Fin 4) (p : M), -C.lap (fun q => B.B i q α β) p = curlA C i p α β)
    (i : Fin 3) (a : Pair) :
    C.lap (fun q => upper B.B q (i,a)) = fun p => -curl C (spaceArray C) p (i,a) := by
  have h₁ : C.lap (fun q => upper B.B q (i,a)) =
      fun p => sign a.val.1 * C.lap (fun q => B.B i q a.val.1 a.val.2) p :=
    lap_const_mul C _ (B.smooth i _ _)
  funext p
  have h₂ : curlA C i p a.val.1 a.val.2 =
      ∑ m, ∑ l, epsilon i m l * C.d (fun q => C.A l.succ q a.val.1 a.val.2) p m :=
    congrFun (congrFun (matrices_curlA C) p) (i,a.val.1,a.val.2)
  have h₃ (m l : Fin 3) : C.d (fun q => spaceArray C q (l,a)) p m =
      sign a.val.1 * C.d (fun q => C.A l.succ q a.val.1 a.val.2) p m :=
    Connection.action_smul (C.smooth_A _ _ _) _ p
  rw [h₁]
  change sign a.val.1 * C.lap (fun q => B.B i q a.val.1 a.val.2) p = _
  rw [neg_eq_iff_eq_neg.mp (h i a.val.1 a.val.2 p),h₂]
  simp only [curl,h₃]
  rw [mul_neg,neg_inj,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- An entry of `-ΔV - curl (TA)` has at most 119 products. -/
theorem potential_combo (hv : C.metric.Vacuum)
    (h : ∀ (i : Fin 3) (α β : Fin 4) (p : M), -C.lap (fun q => B.B i q α β) p = curlA C i p α β)
    (i : Fin 3) (a : Pair) : Combo (potentialSource C B) 119 fun p =>
      -C.lap (fun q => rateArray C B q (i,a)) p - curl C (spaceRate C) p (i,a) := by
  let b (q : M) : ℝ := upper B.B q (i,a)
  let A (l : Fin 3) (q : M) : ℝ := spaceArray C q (l,a)
  let V : M → ℝ := C.T b
  have hb : SmoothScalar I b := potential_smooth B (i,a)
  have hA (l : Fin 3) : SmoothScalar I (A l) := spaceArray_smooth C (l,a)
  have hdA (m l : Fin 3) : SmoothScalar I fun q => C.d (A l) q m := (hA l).directional (C.smooth _)
  -- the two commutators
  have hcurl (p : M) : C.T (C.lap b) p = -∑ x : Fin 3 × Fin 3, epsilon i x.1 x.2 *
      (C.d (C.T (A x.2)) p x.1 + C.a x.1 p * C.T (A x.2) p +
        ∑ r, C.R x.1 r p * C.d (A x.2) p r) := by
    have h₁ : C.lap b = fun p => ∑ x : Fin 3 × Fin 3,
        (-epsilon i x.1 x.2) * C.d (A x.2) p x.1 := by
      rw [show C.lap b = _ from lowered_poisson h i a]
      funext p
      rw [Fintype.sum_prod_type]
      simp only [neg_mul,Finset.sum_neg_distrib]
      rfl
    rw [h₁]
    refine (Connection.action_linear Finset.univ (fun x : Fin 3 × Fin 3 => -epsilon i x.1 x.2)
      (u := fun x q => C.d (A x.2) q x.1) (fun x => hdA x.1 x.2) p).trans ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [neg_mul]
    exact congrArg (fun z => -(epsilon i x.1 x.2 * z)) (TimeWord.time_exchange (hA x.2) x.1 p)
  have hlap (p : M) := C.T_laplacian (C.vacuum_momentum hv) (C.vacuum_lapseEquation hv) hb p
  have hR (p : M) : curl C (spaceRate C) p (i,a) =
      ∑ x : Fin 3 × Fin 3, epsilon i x.1 x.2 * C.d (C.T (A x.2)) p x.1 := by
    rw [Fintype.sum_prod_type]
    rfl
  have he : (fun p => -C.lap (fun q => rateArray C B q (i,a)) p - curl C (spaceRate C) p (i,a)) =
      (∑ x : Fin 3 × Fin 3, epsilon i x.1 x.2 • (C.a x.1 * C.T (A x.2) +
        ∑ r, C.R x.1 r * D I (C.e r.succ) (A x.2))) +
      ((2:ℝ) • (∑ m, ∑ l, C.k m l * (D I (C.e m.succ) (D I (C.e l.succ) b) -
          ∑ r, (fun p => C.r m p r l) * D I (C.e r.succ) b)) +
        (2:ℝ) • (∑ m, C.a m * D I (C.e m.succ) V) + (∑ m, ∑ l, C.k m l * C.k m l) * V +
        (2:ℝ) • (∑ m, ∑ l, C.k m l * C.a m * D I (C.e l.succ) b)) := by
    funext p
    have h₁ := hlap p
    rw [operatorComm,hcurl p] at h₁
    rw [hR p]
    have h₂ : C.lap (fun q => rateArray C B q (i,a)) p = C.lap (C.T b) p := rfl
    rw [h₂]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.sub_apply]
    have h₃ : ∑ x : Fin 3 × Fin 3, epsilon i x.1 x.2 *
        (C.d (C.T (A x.2)) p x.1 + C.a x.1 p * C.T (A x.2) p +
          ∑ r, C.R x.1 r p * C.d (A x.2) p r) =
        ∑ x : Fin 3 × Fin 3, epsilon i x.1 x.2 * C.d (C.T (A x.2)) p x.1 +
          ∑ x : Fin 3 × Fin 3, epsilon i x.1 x.2 * (C.a x.1 p * C.T (A x.2) p +
            ∑ r, C.R x.1 r p * D I (C.e r.succ) (A x.2) p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_assoc,mul_add]
      rfl
    rw [h₃] at h₁
    have h₄ : C.normSqK p = ∑ m, ∑ l, C.k m l p * C.k m l p := by
      simp only [Setting.normSqK,pow_two]
    rw [h₄] at h₁
    simp only [Setting.spatialHessian] at h₁
    change _ = _ + (2 * ∑ m, ∑ l, C.k m l p * (C.d (fun q => C.d b q l) p m -
        ∑ r, C.r m p r l * C.d b p r) + 2 * ∑ m, C.a m p * C.d (C.T b) p m +
          (∑ m, ∑ l, C.k m l p * C.k m l p) * C.T b p +
            2 * ∑ m, ∑ l, C.k m l p * C.a m p * C.d b p l)
    linarith only [h₁]
  rw [he]
  -- the families
  have hS : 𝓔 0 (spaceArray C) ⊆ 𝓔 0 (connectionArray C B) := space_entries
  have hT : 𝓔 0 (timeArray C) ⊆ 𝓔 0 (connectionArray C B) := time_entries
  have hF : 𝓔 0 (gradArray C B) ⊆ 𝓔 0 (connectionArray C B) := grad_entries
  have hV : 𝓔 0 (rateArray C B) ⊆ 𝓔 0 (connectionArray C B) := rate_entries
  have hk (m l : Fin 3) := (k_combo C m l).mono hS le_rfl
  have ha (m : Fin 3) := (a_combo C m).mono hT le_rfl
  have hr (m r l : Fin 3) := (r_combo C m r l).mono hS le_rfl
  have hRc (m r : Fin 3) := (R_combo C m r).mono (low_subset C B) le_rfl
  have hb₀ : b ∈ 𝓔 0 (upper B.B) := value_mem (U := upper B.B) (i,a)
  have hVm : Combo (𝓔 0 (rateArray C B)) 1 V := (Combo.of_mem hb₀).T (potential_smooth B)
  have hdb (l : Fin 3) : Combo (𝓔 0 (gradArray C B)) 1 (D I (C.e l.succ) b) := by
    have h := (Combo.of_mem hb₀).d (potential_smooth B) l
    rwa [entries_grad] at h
  have h₁ : 𝓔 0 (connectionArray C B) * 𝓔 0 (spaceRate C) ⊆ potentialSource C B :=
    subset_union_left.trans subset_union_left
  have h₂ : 𝓔 0 (connectionArray C B) *
      (𝓔 1 (spaceArray C) ∪ 𝓔 1 (gradArray C B) ∪ 𝓔 1 (rateArray C B)) ⊆ potentialSource C B :=
    subset_union_right.trans subset_union_left
  have h₃ : 𝓔 0 (connectionArray C B) * 𝓔 0 (connectionArray C B) * 𝓔 0 (connectionArray C B) ⊆
      potentialSource C B := subset_union_right
  have hAm (l : Fin 3) : A l ∈ 𝓔 0 (spaceArray C) := value_mem (U := spaceArray C) (l,a)
  have hTA (l : Fin 3) : Combo (𝓔 0 (spaceRate C)) 1 (C.T (A l)) :=
    (Combo.of_mem (hAm l)).T (spaceArray_smooth C)
  have hdA' (r l : Fin 3) := ((Combo.of_mem (hAm l)).d (spaceArray_smooth C) r).mono
    (S' := 𝓔 1 (spaceArray C) ∪ 𝓔 1 (gradArray C B) ∪ 𝓔 1 (rateArray C B))
    (subset_union_left.trans subset_union_left) le_rfl
  have hddb (m l : Fin 3) := ((hdb l).d (gradArray_smooth C B) m).mono
    (S' := 𝓔 1 (spaceArray C) ∪ 𝓔 1 (gradArray C B) ∪ 𝓔 1 (rateArray C B))
    (subset_union_right.trans subset_union_left) le_rfl
  have hdV (m : Fin 3) := (hVm.d (rateArray_smooth C B) m).mono
    (S' := 𝓔 1 (spaceArray C) ∪ 𝓔 1 (gradArray C B) ∪ 𝓔 1 (rateArray C B))
    subset_union_right le_rfl
  -- the budgets
  have c₁ : Combo (potentialSource C B) 14 (∑ x : Fin 3 × Fin 3, epsilon i x.1 x.2 •
      (C.a x.1 * C.T (A x.2) + ∑ r, C.R x.1 r * D I (C.e r.succ) (A x.2))) := by
    have h (x : Fin 3 × Fin 3) : Combo (potentialSource C B) 7
        (C.a x.1 * C.T (A x.2) + ∑ r, C.R x.1 r * D I (C.e r.succ) (A x.2)) :=
      ((((ha x.1).mul (hTA x.2)).mono h₁ le_rfl).add (Combo.sum_const fun r : Fin 3 =>
        ((hRc x.1 r).mul (hdA' r x.2)).mono h₂ le_rfl)).mono Subset.rfl (by norm_num)
    refine Combo.sum (fun x => (h x).smul _) ?_
    rw [← Finset.sum_mul,Fintype.sum_prod_type,epsilon_sum]
    norm_num
  have c₂ : Combo (potentialSource C B) 36 (∑ m, ∑ l, C.k m l *
      (D I (C.e m.succ) (D I (C.e l.succ) b) -
        ∑ r, (fun p => C.r m p r l) * D I (C.e r.succ) b)) := by
    have h (m l : Fin 3) : Combo (potentialSource C B) 4 (C.k m l *
        (D I (C.e m.succ) (D I (C.e l.succ) b) -
          ∑ r, (fun p => C.r m p r l) * D I (C.e r.succ) b)) := by
      rw [mul_sub]
      have h₄ := (((hk m l).mul (hddb m l)).mono h₂ le_rfl)
      have h₅ : Combo (potentialSource C B) (1 * (Fintype.card (Fin 3) * (1 * 1)))
          (C.k m l * ∑ r, (fun p => C.r m p r l) * D I (C.e r.succ) b) :=
        ((hk m l).mul (Combo.sum_const fun r : Fin 3 =>
          (hr m r l).mul ((hdb r).mono hF le_rfl))).mono (by rw [← mul_assoc]; exact h₃) le_rfl
      exact (h₄.sub h₅).mono Subset.rfl (by norm_num)
    exact (Combo.sum_const fun m : Fin 3 => Combo.sum_const fun l : Fin 3 => h m l).mono
      Subset.rfl (by norm_num)
  have c₃ : Combo (potentialSource C B) 3 (∑ m, C.a m * D I (C.e m.succ) V) :=
    (Combo.sum_const fun m : Fin 3 => ((ha m).mul (hdV m)).mono h₂ le_rfl).mono Subset.rfl
      (by norm_num)
  have c₄ : Combo (potentialSource C B) 9 ((∑ m, ∑ l, C.k m l * C.k m l) * V) :=
    ((Combo.sum_const fun m : Fin 3 => Combo.sum_const fun l : Fin 3 =>
      (hk m l).mul (hk m l)).mul (hVm.mono hV le_rfl)).mono h₃ (by norm_num)
  have c₅ : Combo (potentialSource C B) 9 (∑ m, ∑ l, C.k m l * C.a m * D I (C.e l.succ) b) :=
    (Combo.sum_const fun m : Fin 3 => Combo.sum_const fun l : Fin 3 =>
      (((hk m l).mul (ha m)).mul ((hdb l).mono hF le_rfl)).mono h₃ le_rfl).mono Subset.rfl
        (by norm_num)
  exact (c₁.add ((((c₂.smul 2).add (c₃.smul 2)).add c₄).add (c₅.smul 2))).mono Subset.rfl
    (by norm_num)

theorem potential_represented (hv : C.metric.Vacuum)
    (h : ∀ (i : Fin 3) (α β : Fin 4) (p : M), -C.lap (fun q => B.B i q α β) p = curlA C i p α β) :
    Represented (potentialSource C B) (18 * 119) fun p a =>
      -lapField C (rateArray C B) p a - curl C (spaceRate C) p a := by
  have h : Represented (potentialSource C B) (Fintype.card (Fin 3 × Pair) * 119) fun p a =>
      -lapField C (rateArray C B) p a - curl C (spaceRate C) p a :=
    .of_entries fun a => potential_combo C B hv h a.1 a.2
  exact h

end Curvature.Recovery.CapProducts
