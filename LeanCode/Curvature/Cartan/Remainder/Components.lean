import Curvature.Cartan.Decomposition
import Curvature.Recovery.Setting.Bounds

/-!
# Components and the pointwise bound of the remainder

Lemma `st:cartan-wave:remainder`, first part. The remainder of the matrix decomposition has the
derivatives of `ℰ₀ = A₀` and `ℰ_i = E_i = A_i - (curl B)_i`. The entry `(0,0)` vanishes, so that
`T A₀` does not occur. The arrays are those of the recovery setting. Hence `|TE|`, `|dE|`, `|dA₀|`
and `|𝐀|` are the Euclidean lengths of `time C (curlError C B)`, `grad C (curlError C B)`,
`grad C (temporalField C)` and `connectionField C`. The differences of derivatives, the bracket
contraction and the commutator are each a difference of an array and its transpose.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cartan.Remainder

open Connection (D Mat Setting matrix sign)
open DivCurl (arrayNorm arrayNorm_add arrayNorm_contract arrayNorm_nonneg arrayNorm_reindex
  arrayNorm_sq)
open Recovery (connectionField curlError grad matrices temporalField time)

/-! ### Transposed arrays -/

section Arrays

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem length_neg (u : κ → ℝ) : arrayNorm (fun a => -u a) = arrayNorm u := by
  simp only [DivCurl.arrayNorm,neg_sq]

theorem length_sub (u v : κ → ℝ) : arrayNorm (fun a => u a - v a) ≤ arrayNorm u + arrayNorm v := by
  refine (le_of_eq (congrArg arrayNorm ?_)).trans ((arrayNorm_add u fun a => -v a).trans_eq
    (congrArg (arrayNorm u + ·) (length_neg v)))
  exact funext fun a => sub_eq_add_neg _ _

/-- The difference of an array and its transpose in the first pair of indices. -/
theorem length_transpose (u : (ι × ι) × κ → ℝ) :
    arrayNorm (fun a : (ι × ι) × κ => u a - u (a.1.swap,a.2)) ≤ 2 * arrayNorm u := by
  have h : arrayNorm (fun a : (ι × ι) × κ => u (a.1.swap,a.2)) = arrayNorm u :=
    arrayNorm_reindex ((Equiv.prodComm ι ι).prodCongr (Equiv.refl κ)) u
  linarith only [length_sub u fun a => u (a.1.swap,a.2),h]

end Arrays

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (P : Potential I M) (C : Setting I g t) (p : M)

/-! ### The components -/

/-- The entry `(0,0)` of the remainder vanishes. -/
theorem component_zero : P.Zmat C 0 0 p = 0 := by
  have h : ∀ e, C.structureCoeff 0 0 e p = 0 := fun e => by rw [C.structure_eq,sub_self]
  have hc : Connection.comm (C.A 0 p) (C.A 0 p) = 0 := sub_self _
  simp only [Potential.Zmat,h,zero_smul,Finset.sum_const_zero,sub_self,hc,add_zero]

/-- `Z_{0i} = T E_i - e_i A₀ - C_{0i}^λ A_λ + [A₀,A_i]`. -/
theorem component_temporal (i : Fin 3) : P.Zmat C 0 i.succ p =
    matrix C.T (P.error C i) p - matrix (D I (C.e i.succ)) (C.A 0) p -
      (∑ l, C.structureCoeff 0 i.succ l p • C.A l p) +
        Connection.comm (C.A 0 p) (C.A i.succ p) := rfl

/-- `Z_{ij} = e_i E_j - e_j E_i - C_{ij}^λ A_λ + [A_i,A_j]`. -/
theorem component_spatial (i j : Fin 3) : P.Zmat C i.succ j.succ p =
    matrix (D I (C.e i.succ)) (P.error C j) p - matrix (D I (C.e j.succ)) (P.error C i) p -
      (∑ l, C.structureCoeff i.succ j.succ l p • C.A l p) +
        Connection.comm (C.A i.succ p) (C.A j.succ p) := rfl

/-! ### The array of the remainder -/

/-- All the entries of the lowered remainder `Z`. -/
def remainderArray (a : (Fin 4 × Fin 4) × Fin 4 × Fin 4) : ℝ := P.Z C p a.1.1 a.1.2 a.2.1 a.2.2

/-- The length of the remainder is the Euclidean norm of its components. -/
theorem remainder_length : arrayNorm (remainderArray P C p) = DivCurl.spacetimeNorm (P.Z C p) := by
  simp only [DivCurl.arrayNorm,DivCurl.spacetimeNorm,Fintype.sum_prod_type,remainderArray]

/-- Lowering the row only flips signs. -/
theorem remainder_mixed : arrayNorm (remainderArray P C p) =
    arrayNorm fun a : (Fin 4 × Fin 4) × Fin 4 × Fin 4 => P.Zmat C a.1.1 a.1.2 p a.2.1 a.2.2 := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
  change (sign a.2.1 * P.Zmat C a.1.1 a.1.2 p a.2.1 a.2.2) ^ 2 = _
  rw [mul_pow,sq (sign a.2.1),Connection.sign_mul,one_mul]

/-- The derivatives in the remainder without the entry `T A₀`. -/
private def derivatives (a : (Fin 4 × Fin 4) × Fin 4 × Fin 4) : ℝ :=
  if a.1 = (0,0) then 0 else matrix (D I (C.e a.1.1)) (P.errorForm C a.1.2) p a.2.1 a.2.2

private theorem derivatives_le : arrayNorm (derivatives P C p) ≤
    arrayNorm (time C (curlError C P.B) p) + arrayNorm (grad C (curlError C P.B) p) +
      arrayNorm (grad C (temporalField C) p) := by
  have h₁ (i : Fin 3) (c : Fin 4 × Fin 4) :
      matrix (D I (C.e 0)) (P.errorForm C i.succ) p c.1 c.2 =
        time C (curlError C P.B) p (i,c) :=
    congrArg (fun U : M → Fin 3 × Fin 4 × Fin 4 → ℝ => time C U p (i,c))
      (Recovery.matrices_error C P)
  have h₂ (i j : Fin 3) (c : Fin 4 × Fin 4) :
      matrix (D I (C.e i.succ)) (P.errorForm C j.succ) p c.1 c.2 =
        grad C (curlError C P.B) p (i,j,c) :=
    congrArg (fun U : M → Fin 3 × Fin 4 × Fin 4 → ℝ => grad C U p (i,j,c))
      (Recovery.matrices_error C P)
  have h₃ (i : Fin 3) (c : Fin 4 × Fin 4) :
      matrix (D I (C.e i.succ)) (P.errorForm C 0) p c.1 c.2 =
        grad C (temporalField C) p (i,(),c) := rfl
  have hz (j : Fin 3) : ((0:Fin 4),j.succ) ≠ (0,0) := fun h =>
    Fin.succ_ne_zero j (congrArg Prod.snd h)
  have hs (i : Fin 3) (b : Fin 4) : (i.succ,b) ≠ (0,0) := fun h =>
    Fin.succ_ne_zero i (congrArg Prod.fst h)
  have he : arrayNorm (derivatives P C p) ^ 2 =
      arrayNorm (time C (curlError C P.B) p) ^ 2 + (arrayNorm (grad C (temporalField C) p) ^ 2 +
        arrayNorm (grad C (curlError C P.B) p) ^ 2) := by
    have e₀ : arrayNorm (derivatives P C p) ^ 2 =
        ∑ a, ∑ b, ∑ c, derivatives P C p ((a,b),c) ^ 2 := by
      rw [arrayNorm_sq,Fintype.sum_prod_type,Fintype.sum_prod_type]
    have e₁ : arrayNorm (time C (curlError C P.B) p) ^ 2 =
        ∑ j, ∑ c, time C (curlError C P.B) p (j,c) ^ 2 := by
      rw [arrayNorm_sq,Fintype.sum_prod_type]
    have e₂ : arrayNorm (grad C (temporalField C) p) ^ 2 =
        ∑ i, ∑ c, grad C (temporalField C) p (i,(),c) ^ 2 := by
      rw [arrayNorm_sq,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type,Fintype.sum_unique]
    have e₃ : arrayNorm (grad C (curlError C P.B) p) ^ 2 =
        ∑ i, ∑ j, ∑ c, grad C (curlError C P.B) p (i,j,c) ^ 2 := by
      rw [arrayNorm_sq,Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
    have h₀ : ∑ c : Fin 4 × Fin 4, derivatives P C p ((0,0),c) ^ 2 = 0 := by
      simp [derivatives]
    have h₄ : ∑ b, ∑ c, derivatives P C p ((0,b),c) ^ 2 =
        ∑ j : Fin 3, ∑ c, derivatives P C p ((0,j.succ),c) ^ 2 := by
      rw [Fin.sum_univ_succ,h₀,zero_add]
    rw [e₀,e₁,e₂,e₃,Fin.sum_univ_succ,h₄]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_)
      ((Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_add_distrib)
    · rw [derivatives,if_neg (hz j),h₁]
    · rw [Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => ?_)
        (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_)
      · rw [derivatives,if_neg (hs i 0),h₃]
      · rw [derivatives,if_neg (hs i j.succ),h₂]
  have a := arrayNorm_nonneg (time C (curlError C P.B) p)
  have b := arrayNorm_nonneg (grad C (curlError C P.B) p)
  have c := arrayNorm_nonneg (grad C (temporalField C) p)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [he]
  nlinarith only [mul_nonneg a b,mul_nonneg a c,mul_nonneg b c]

/-- The torsion-free bracket has the coefficients `C_{ab}^c = (A_a)^c_b - (A_b)^c_a`. -/
theorem bracket_length :
    arrayNorm (fun a : (Fin 4 × Fin 4) × Fin 4 => C.structureCoeff a.1.1 a.1.2 a.2 p) ≤
      2 * arrayNorm (connectionField C p) := by
  let e : (Fin 4 × Fin 4) × Fin 4 ≃ Fin 4 × Fin 4 × Fin 4 :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  have h := length_transpose (connectionField C p ∘ e)
  rw [arrayNorm_reindex] at h
  refine (le_of_eq (congrArg arrayNorm (funext fun a => ?_))).trans h
  exact C.structure_eq _ _ _ _

private theorem bracket_le : arrayNorm (fun a : (Fin 4 × Fin 4) × Fin 4 × Fin 4 =>
      ∑ l, C.structureCoeff a.1.1 a.1.2 l p * C.A l p a.2.1 a.2.2) ≤
    2 * arrayNorm (connectionField C p) ^ 2 := by
  have h := arrayNorm_contract
    (fun a : (Fin 4 × Fin 4) × Fin 4 => C.structureCoeff a.1.1 a.1.2 a.2 p) (connectionField C p)
  refine h.trans ((mul_le_mul_of_nonneg_right (bracket_length C p)
    (arrayNorm_nonneg _)).trans_eq ?_)
  ring

private theorem product_le : arrayNorm (fun a : (Fin 4 × Fin 4) × Fin 4 × Fin 4 =>
      ∑ m, C.A a.1.1 p a.2.1 m * C.A a.1.2 p m a.2.2) ≤ arrayNorm (connectionField C p) ^ 2 := by
  let e₁ : (Fin 4 × Fin 4) × Fin 4 ≃ Fin 4 × Fin 4 × Fin 4 := Equiv.prodAssoc _ _ _
  let e₂ : Fin 4 × Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 × Fin 4 :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  let e₃ : (Fin 4 × Fin 4) × Fin 4 × Fin 4 ≃ (Fin 4 × Fin 4) × Fin 4 × Fin 4 :=
    Equiv.prodProdProdComm _ _ _ _
  have h := arrayNorm_contract (connectionField C p ∘ e₁) (connectionField C p ∘ e₂)
  rw [arrayNorm_reindex,arrayNorm_reindex,← arrayNorm_reindex e₃] at h
  exact h.trans_eq (sq _).symm

private theorem commutator_le : arrayNorm (fun a : (Fin 4 × Fin 4) × Fin 4 × Fin 4 =>
      Connection.comm (C.A a.1.1 p) (C.A a.1.2 p) a.2.1 a.2.2) ≤
    2 * arrayNorm (connectionField C p) ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (product_le C p) zero_le_two)
  refine (le_of_eq (congrArg arrayNorm (funext fun a => ?_))).trans (length_transpose _)
  change (C.A a.1.1 p * C.A a.1.2 p - C.A a.1.2 p * C.A a.1.1 p) a.2.1 a.2.2 = _
  rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
  rfl

/-- **The pointwise bound of the remainder.** -/
theorem remainder_le : arrayNorm (remainderArray P C p) ≤
    4 * (arrayNorm (time C (curlError C P.B) p) + arrayNorm (grad C (curlError C P.B) p) +
      arrayNorm (grad C (temporalField C) p) + arrayNorm (connectionField C p) ^ 2) := by
  have hd : arrayNorm (fun a : (Fin 4 × Fin 4) × Fin 4 × Fin 4 =>
      matrix (D I (C.e a.1.1)) (P.errorForm C a.1.2) p a.2.1 a.2.2 -
        matrix (D I (C.e a.1.2)) (P.errorForm C a.1.1) p a.2.1 a.2.2) ≤
      2 * arrayNorm (derivatives P C p) := by
    refine (le_of_eq (congrArg arrayNorm (funext fun a => ?_))).trans (length_transpose _)
    obtain ⟨⟨a,b⟩,c⟩ := a
    by_cases h : (a,b) = (0,0)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [derivatives]
    · have h' : (b,a) ≠ (0,0) := fun h' => h (congrArg Prod.swap h')
      simp only [derivatives,if_neg h,Prod.swap_prod_mk,if_neg h']
  have hs := (length_sub _ _).trans (add_le_add hd (bracket_le C p))
  have ha := (arrayNorm_add _ _).trans (add_le_add hs (commutator_le C p))
  rw [remainder_mixed]
  refine (le_of_eq (congrArg arrayNorm (funext fun a => ?_))).trans (ha.trans ?_)
  · simp only [Potential.Zmat,Matrix.add_apply,Matrix.sub_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Pi.add_apply]
  · linarith only [derivatives_le P C p,arrayNorm_nonneg (time C (curlError C P.B) p),
      arrayNorm_nonneg (grad C (curlError C P.B) p),
      arrayNorm_nonneg (grad C (temporalField C) p)]

end Curvature.Cartan.Remainder
