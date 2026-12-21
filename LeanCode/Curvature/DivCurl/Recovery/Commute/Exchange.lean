import Curvature.DivCurl.Recovery.Commute.Jets
import Curvature.Geometry.CurvatureTensor
import Curvature.Tensor.Commutation

/-!
# An adjacent exchange at arbitrary depth

Step 2 of `st:a21-intrinsic-recovery:bounds`. The acted-on tensor already
has the derivative slots of the inner list. Every slot receives the
negative curvature action. The outer list differentiates both factors
and leaves the inverse metric unchanged.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.Recovery.Commute
open Tensor
open Harmonic (X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]
    {g : BilinearField 𝓘(ℝ, X) M} (hg : IsRiemannian 𝓘(ℝ, X) g) {s : ℕ} {p : M}

theorem inv_gram (x : Based M) (i j : Spatial) :
    inv hg i j x = Initial.inverseGram hg x.2 i j := by
  rw [inv,entry,SmoothMetric.inverseTensorField,inverseTensor_components _ _ _ (hg.symm x.1)]
  rfl

theorem curvature_regular : RegularOn Initial.basis ∞ (hg.jetTensor 0) univ :=
  hg.smooth_curvatureTensor Initial.basis

theorem mixed_entry (x : Based M) (a b u k : Spatial) :
    x.2.dualBasis u (hg.mixed x.1 (x.2 a) (x.2 b) (x.2 k)) =
      ∑ v, inv hg u v x * entry (hg.jetTensor 0) Fin.elim0 ![v,k,a,b] x := by
  have he := raise_components x.2 (hg.flat x.1) (hg.symm x.1) (0 : Fin 1) (0 : Fin 4)
    (hg.curvatureTensor x.1) Fin.elim0 ![k,a,b] u
  change components x.2 1 3 (hg.mixedTensor x.1) _ = _ at he
  rw [components_eq_evaluate, hg.mixedTensor_apply] at he
  refine he.trans (Finset.sum_congr rfl fun v _ => ?_)
  rw [inv_gram]
  have hv : Fin.insertNth (α := fun _ => Spatial) (0 : Fin 4) v ![k,a,b] = ![v,k,a,b] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  rfl

variable {F : Field X M 0 s} (hF : RegularOn Initial.basis ∞ F univ)

/-- Exact formula with all old slots included and no orthonormality
requirement on the basis. -/
theorem exchange (J : Fin s → Spatial) (P Q : List Spatial) (a b : Spatial) (x : Based M) :
    jet hg hF J (P ++ a :: b :: Q) x - jet hg hF J (P ++ b :: a :: Q) x =
      -(∑ j : Fin (s+Q.length), ∑ u, ∑ v, inv hg u v x *
        prod (jet hg (curvature_regular hg) ![v,extend Q J j,a,b])
          (jet hg (jets_regular hg hF Q.length) (Function.update (extend Q J) j u)) P x) := by
  have h₁ := ((ordered_jet hg hF J).append (a::b::Q)).sub
    ((ordered_jet hg hF J).append (b::a::Q))
  have h₂ := (ordered_sum fun j : Fin (s+Q.length) => ordered_sum fun u =>
    ordered_sum fun v => ((ordered_jet hg (curvature_regular hg) ![v,extend Q J j,a,b]).prod
      (ordered_jet hg (jets_regular hg hF Q.length)
        (Function.update (extend Q J) j u))).inv_mul u v).neg
  refine h₁.eq h₂ ?_ P x
  intro y
  have he := covariant_commutation_lower hg.toSmoothMetric isOpen_univ
    (mem_univ y.1) (jets_regular hg hF Q.length) y.2 (y.2 a) (y.2 b) (extend Q J)
  rw [insert_basis,insert_basis,insert_basis,insert_basis,
    ← IsRiemannian.covJets_succ,← IsRiemannian.covJets_succ] at he
  refine he.trans ?_
  simp only [mixed_entry hg, Finset.sum_mul, mul_assoc, prod_nil, jet_nil]
  rfl

/-- A fixed coefficient depending on the order will absorb the
multiplicities, so the scalar convolution has no binomial factors. -/
def convolution (A B : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), A i * B (n-i)

theorem convolution_nonneg {A B : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (n : ℕ) : 0 ≤ convolution A B n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hA _) (hB _)

theorem le_convolution {A B : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    {i j n : ℕ} (h : i + j = n) : A i * B j ≤ convolution A B n := by
  have hi : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  rw [show j = n-i by omega]
  exact Finset.single_le_sum (f := fun i => A i * B (n-i))
    (fun _ _ => mul_nonneg (hA _) (hB _)) hi

def length (t : ℕ) (p : M) := hg.tensorNorm (hg.covJets hF.coarea t p)

theorem length_nonneg (p : M) (t : ℕ) : 0 ≤ length hg hF t p := Real.sqrt_nonneg _

def error (n : ℕ) (p : M) : ℝ :=
  convolution (fun i => length hg (curvature_regular hg) i p) (fun j => length hg hF j p) n

theorem error_nonneg (n : ℕ) (p : M) : 0 ≤ error hg hF n p :=
  convolution_nonneg (length_nonneg hg _ p) (length_nonneg hg _ p) n

theorem exchange_bound (J : Fin s → Spatial) (P Q : List Spatial) (a b : Spatial)
    (e : Frame hg p) {n : ℕ} (hn : P.length + Q.length = n) :
    |jet hg hF J (P ++ a :: b :: Q) ⟨p,e.val⟩ - jet hg hF J (P ++ b :: a :: Q) ⟨p,e.val⟩| ≤
      ((s+n : ℕ) : ℝ) * (3 * (2 ^ n * error hg hF n p)) := by
  rw [exchange]
  simp only [inv_frame,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq,abs_neg]
  have h (j : Fin (s+Q.length)) (u : Spatial) :
      |prod (jet hg (curvature_regular hg) ![u,extend Q J j,a,b])
        (jet hg (jets_regular hg hF Q.length) (Function.update (extend Q J) j u)) P ⟨p,e.val⟩| ≤
          2 ^ n * error hg hF n p := by
    refine (abs_prod_le _ _ _ _ (C := error hg hF n p) ?_).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
        (error_nonneg hg hF n p))
    intro I K hIK
    exact (mul_le_mul (abs_jet_le hg _ _ _ e) (abs_jet_shift_le hg hF _ _ _ e)
      (abs_nonneg _) (Real.sqrt_nonneg _)).trans
        (le_convolution (length_nonneg hg (curvature_regular hg) p)
          (length_nonneg hg hF p) (i := I.length) (j := K.length + Q.length) (by omega))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hi (j : Fin (s+Q.length)) :=
    (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun u _ => h j u)
  refine (Finset.sum_le_sum fun j _ => hi j).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Spatial,
    Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
    (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (error_nonneg hg hF n p)))

theorem move_bound (J : Fin s → Spatial) (P Q : List Spatial) (a : Spatial)
    (e : Frame hg p) {n : ℕ} (hn : P.length + Q.length = n + 1) :
    |jet hg hF J (P ++ a :: Q) ⟨p,e.val⟩ - jet hg hF J (P ++ Q ++ [a]) ⟨p,e.val⟩| ≤
      Q.length * (((s+n : ℕ) : ℝ) * (3 * (2 ^ n * error hg hF n p))) := by
  induction Q generalizing P with
  | nil => simp
  | cons b Q ih =>
    rw [List.length_cons] at hn
    have h₁ := exchange_bound hg hF J P Q a b e (n := n) (by omega)
    have h₂ := ih (P ++ [b]) (by simp; omega)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h₂
    simp only [List.append_assoc,List.cons_append,List.length_cons,Nat.cast_succ]
    exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Curvature.DivCurl.Recovery.Commute
