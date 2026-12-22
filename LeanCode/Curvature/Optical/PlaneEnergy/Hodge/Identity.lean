import Curvature.Geometry.RiemannianGauss
import Curvature.Optical.PlaneEnergy.Hodge.Slots
import Curvature.Tensor.Commutation

/-!
# The divergence of the current on a surface

For `st:fd109-2:face-hodge`. In an orthonormal basis at one point the
divergence is the square of the derivative, minus half the square of its
alternating part, minus the square of its trace, plus curvature. The
commutator acts on every slot. On a surface all of its entries are zero
or half the scalar curvature up to sign.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PlaneHodge

open Tensor
open DivCurl.Recovery.Current (combine combine_add vector vectorTensor vector_regular
  regular_combine covAlong_combine)

variable {E M ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {g : BilinearField 𝓘(ℝ,E) M} {p : M} {n : ℕ}

local notation "I₀" => 𝓘(ℝ,E)

local instance tangentFinite (p : M) : FiniteDimensional ℝ (TangentSpace I₀ p) :=
  tangent_finite I₀ p

variable (hg : IsRiemannian 𝓘(ℝ,E) g) (b : Basis ι ℝ E) (F : Field E M 0 (n+1))
    (e : Basis κ ℝ (TangentSpace 𝓘(ℝ,E) p))

local notation "dF" => covariantDerivative b hg.toSmoothMetric F

/-- Second derivative with the outer direction first. -/
def hess (i j k : κ) (I : Fin n → κ) : ℝ :=
  jet e (Tensor.insert 0 (e i) (covariantDerivative b hg.toSmoothMetric dF p)) j k I

variable {b F}

private theorem covAt_vectorTensor (hF : RegularOn b ∞ F univ) (v : TangentSpace I₀ p) :
    covAt b hg.toSmoothMetric (vectorTensor hg b 0 F) p v =
      combine (hg.flat p) 0 (product (Tensor.insert 0 v (dF p)) (dF p)) +
      combine (hg.flat p) 0 (product (F p)
        (Tensor.insert 0 v (covariantDerivative b hg.toSmoothMetric dF p))) := by
  classical
  let X : TangentField E M := Function.update (0 : TangentField E M) p v
  have hZ := smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hF
  have h := covAlong_combine hg.toSmoothMetric X 0 isOpen_univ (mem_univ p) (hF.product hZ)
  rw [covAlong_product hg.toSmoothMetric X isOpen_univ (mem_univ p) hF hZ,combine_add] at h
  simp only [covAlong,show X p = v from Function.update_self ..] at h
  rw [covariantDerivative_insert,covariantDerivative_insert]
  exact h

theorem divergence_expansion (hF : RegularOn b ∞ F univ)
    (he : ∀ i j, hg.flat p (e i) (e j) = if i = j then 1 else 0) :
    hg.divergence (vector hg b 0 F) p =
      ∑ i, ((∑ j, ∑ I, (jet e (dF p) i j I * jet e (dF p) j i I -
          jet e (dF p) i i I * jet e (dF p) j j I)) +
        ∑ j, ∑ I, (entry e (F p) j I * hess hg b F e i j i I -
          entry e (F p) i I * hess hg b F e i j j I)) := by
  rw [SmoothMetric.divergence,LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change e.repr (hg.vectorDerivative (vector hg b 0 F) p (e i)) i = _
  unfold vector
  rw [← vectorFieldEquiv_covAt b hg.toSmoothMetric isOpen_univ (mem_univ p)
    (vector_regular hg 0 hF),vector_component,covAt_vectorTensor hg hF,map_add,Pi.add_apply,
    combine_components _ (hg.symm p) e he,combine_components _ (hg.symm p) e he]
  simp only [entry,insert_basis,jet,hess]

/-- Curvature acts negatively on every covariant slot, including the first. -/
def action (F : Field E M 0 (n+1)) (i j k : κ) (I : Fin n → κ) : ℝ :=
  -∑ l, ∑ u, hg.toSmoothMetric.four p (e i) (e j) (e u) (e (Fin.cons (α := fun _ => κ) k I l)) *
    components e 0 _ (F p) (Fin.elim0,Function.update (Fin.cons (α := fun _ => κ) k I) l u)

/-- The curvature term in the divergence of the current. -/
def error (F : Field E M 0 (n+1)) : ℝ :=
  ∑ i, ∑ j, ∑ I, entry e (F p) j I * action hg e F i j i I

theorem commute (hF : RegularOn b ∞ F univ)
    (he : ∀ i j, hg.flat p (e i) (e j) = if i = j then 1 else 0) (i j k : κ) (I : Fin n → κ) :
    hess hg b F e i j k I - hess hg b F e j i k I = action hg e F i j k I := by
  have h := covariant_commutation_lower hg.toSmoothMetric isOpen_univ (mem_univ p)
    hF e (e i) (e j) (Fin.cons k I)
  simp only [insert_basis] at h
  simp only [hess,jet,insert_basis]
  refine h.trans ?_
  unfold action
  refine congrArg Neg.neg (Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun u _ => congrArg (· * _) ?_)
  have hv (v : TangentSpace 𝓘(ℝ,E) p) : e.dualBasis u v = g p v (e u) := by
    have hd : e.dualBasis u = (hg.flat p (e u) : Dual ℝ (TangentSpace 𝓘(ℝ,E) p)) := by
      refine e.ext fun a => ?_
      rw [Basis.dualBasis_apply,Basis.repr_self,he,Finsupp.single_apply]
      simp only [eq_comm]
    rw [hd]
    exact hg.symm p _ _
  rw [hv]
  exact (hg.toSmoothMetric.lower_mixed ..).symm

/-- The divergence identity for the first slot, with the trace, the
alternating part and the commutator in one orthonormal basis. -/
theorem divergence_identity (hF : RegularOn b ∞ F univ)
    (he : ∀ i j, hg.flat p (e i) (e j) = if i = j then 1 else 0) :
    hg.divergence (vector hg b 0 F) p =
      metricNorm (hg.flat p) (dF p) ^ 2 -
      (1/2) * (∑ i, ∑ j, ∑ I, (jet e (dF p) i j I - jet e (dF p) j i I) ^ 2) -
      (∑ I, (∑ i, jet e (dF p) i i I) ^ 2) + error hg e F := by
  rw [divergence_expansion hg e hF he,Finset.sum_add_distrib,principal,interchange,
    jet_sq (hg.flat p) e he]
  simp only [error,commute hg e hF he]

/-- Half the scalar curvature. -/
def gauss (hg : IsRiemannian 𝓘(ℝ,E) g) (p : M) : ℝ := hg.toSmoothMetric.scalar p / 2

theorem four_le (e : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ,E) p))
    (he : ∀ i j, hg.flat p (e i) (e j) = if i = j then 1 else 0) (i j k l : Fin 2) :
    |hg.toSmoothMetric.four p (e i) (e j) (e k) (e l)| ≤ |gauss hg p| := by
  let R := hg.toSmoothMetric
  have hg' : gauss hg p = R.four p (e 0) (e 1) (e 0) (e 1) := by
    rw [gauss,hg.scalar_two e he]
    exact mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)
  have h₁ (u z w : TangentSpace 𝓘(ℝ,E) p) : R.four p u u z w = 0 := by
    linarith only [R.four_swap_first (p := p) u u z w]
  have h₂ (u v z : TangentSpace 𝓘(ℝ,E) p) : R.four p u v z z = 0 := by
    linarith only [R.four_swap_last (p := p) u v z z]
  change |R.four p (e i) (e j) (e k) (e l)| ≤ _
  rw [hg']
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta,Fin.mk_one,h₁,h₂,abs_zero,abs_nonneg,le_refl]
  · rw [R.four_swap_last,abs_neg]
  · rw [R.four_swap_first,abs_neg]
  · rw [R.four_swap_first,R.four_swap_last,neg_neg]

/-- A crude constant which depends only on the rank. -/
def currentCost (n : ℕ) : ℝ := 8 * 2 ^ n * (n+1)

theorem currentCost_pos (n : ℕ) : 0 < currentCost n := by unfold currentCost; positivity

private theorem sum_le {A : Type*} [Fintype A] {f : A → ℝ} {c : ℝ} (h : ∀ a, |f a| ≤ c) :
    |∑ a, f a| ≤ Fintype.card A * c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => h a).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem error_le (e : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ,E) p))
    (he : ∀ i j, hg.flat p (e i) (e j) = if i = j then 1 else 0) :
    |error hg e F| ≤ currentCost n * (|gauss hg p| * metricNorm (hg.flat p) (F p) ^ 2) := by
  let N := metricNorm (hg.flat p) (F p)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hf (J : Fin (n+1) → Fin 2) : |components e 0 _ (F p) (Fin.elim0,J)| ≤ N :=
    component_le (hg.flat p) e he (F p) J
  have ha (i j k : Fin 2) (I : Fin n → Fin 2) :
      |action hg e F i j k I| ≤ Fintype.card (Fin (n+1)) *
        (Fintype.card (Fin 2) * (|gauss hg p| * N)) := by
    rw [action,abs_neg]
    refine sum_le fun l => sum_le fun u => ?_
    rw [abs_mul]
    exact mul_le_mul (four_le hg e he _ _ _ _) (hf _) (abs_nonneg _) (abs_nonneg _)
  have h : |error hg e F| ≤ Fintype.card (Fin 2) * (Fintype.card (Fin 2) *
      (Fintype.card (Fin n → Fin 2) * (N * (Fintype.card (Fin (n+1)) *
        (Fintype.card (Fin 2) * (|gauss hg p| * N)))))) := by
    rw [error]
    refine sum_le fun i => sum_le fun j => sum_le fun I => ?_
    rw [abs_mul]
    exact mul_le_mul (hf _) (ha _ _ _ _) (abs_nonneg _) hN
  refine h.trans_eq ?_
  simp only [Fintype.card_fin,Fintype.card_fun,currentCost]
  push_cast
  ring

end Curvature.Optical.PlaneHodge
