import Curvature.Recovery.Lists.Families

/-!
# Commuting a contracted spatial derivative

Lemma `st:fd171-1:spatial`. For coefficients `b_m` the product rule and the spatial bracket give
`b_m e_m e_s A_u = e_s (b_m e_m A_u) - (e_s b_m) e_m A_u + b_m C_ms^p e_p A_u`. When `b_m` is a
signed entry of `A_m` at a fixed pair of positions, the first two sums are generators of the first
and second type of `𝒫` at each entry of `A_u`.
-/

open Matrix Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Family FrameAlgebra Mat Setting matD matD_smul matD_apply matrix D evm)
open Connection.Family

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The principal part `e_s (b_m e_m A_u) - (e_s b_m) e_m A_u`. -/
def contractedPrincipal (f : Fin 3 → B) (s u : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  matD (E.d s) (∑ m, f m • matD (E.d m) (E.A u.succ)) -
    ∑ m, E.d s (f m) • matD (E.d m) (E.A u.succ)

/-- The part `b_m C_ms^p e_p A_u` from the spatial bracket. -/
def contractedBracket (f : Fin 3 → B) (s u : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  ∑ m, ∑ p, (f m * bracketCoeff E m s p) • matD (E.d p) (E.A u.succ)

/-- The spatial bracket on matrices. -/
theorem matD_space_space (m s : Fin 3) (U : Matrix (Fin 4) (Fin 4) B) :
    matD (E.d m) (matD (E.d s) U) =
      matD (E.d s) (matD (E.d m) U) + ∑ p, bracketCoeff E m s p • matD (E.d p) U := by
  ext α β
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,matD_apply,smul_eq_mul]
  exact E.space_space m s (U α β)

theorem contracted_second (f : Fin 3 → B) (s u : Fin 3) :
    ∑ m, f m • matD (E.d m) (matD (E.d s) (E.A u.succ)) =
      contractedPrincipal E f s u + contractedBracket E f s u := by
  simp only [contractedPrincipal,contractedBracket,map_sum,matD_smul,matD_space_space E _ s,
    smul_add,Finset.smul_sum,smul_smul,Finset.sum_add_distrib]
  abel

variable {E} {f : Fin 3 → B} {σ : ℝ} {α β : Fin 4}

/-- At a fixed entry of `A_u` the principal part has two generators. -/
theorem contractedPrincipal_list (hσ : |σ| ≤ 1) (hf : ∀ m, f m = σ • E.A m.succ α β)
    (s u : Fin 3) (γ δ : Fin 4) : Listed (nullSet E) 2 1 (contractedPrincipal E f s u γ δ) := by
  have he : contractedPrincipal E f s u γ δ =
      σ • nullFirst E α β γ δ s u - σ • nullSecond E α β γ δ s u := by
    simp only [contractedPrincipal,nullFirst,nullSecond,Matrix.sub_apply,matD_apply,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hf,smul_mul_assoc,← Finset.smul_sum,
      Derivation.map_smul]
  rw [he]
  exact ((null_first E α β γ δ s u).smul σ (by rwa [mul_one])).sub
    ((null_second E α β γ δ s u).smul σ (by rwa [mul_one]))

theorem contractedBracket_list (hf : ∀ m, UnitList E space 1 (f m)) (s u : Fin 3) :
    UnitMat E (conn * conn * space.d) 18 (contractedBracket E f s u) :=
  (UnitMat.sum fun m => UnitMat.sum fun p =>
    ((hf m).mul (bracket_list E m s p)).scalar ((space_mat E u).d p)).into _ 18

end Algebra

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The coefficient `b_m = σ (A_m)^α_β`. -/
def signedEntry (σ : ℝ) (α β : Fin 4) (m : Fin 3) (p : M) : ℝ := σ * C.A m.succ p α β

/-- **Lemma** `st:fd171-1:spatial`. For a sign `σ` and `b_m = σ (A_m)^α_β`, the contracted second
derivative `∑ b_m e_m e_s A_u` is the sum of a matrix `P` with two generators from `𝒫` in each
entry and a matrix `N` with at most eighteen products from `ℬ² d𝒜`. -/
theorem contracted_spatial (s u : Fin 3) (α β : Fin 4) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {P N : M → Mat}
    (hP : P = fun p => matrix (D I (C.e s.succ)) (fun q => ∑ m : Fin 3,
        signedEntry C σ α β m q • matrix (D I (C.e m.succ)) (C.A u.succ) q) p -
      ∑ m : Fin 3, C.d (signedEntry C σ α β m) p s • matrix (D I (C.e m.succ)) (C.A u.succ) p)
    (hN : N = fun p => ∑ m : Fin 3, ∑ j : Fin 3,
      (signedEntry C σ α β m p * spatialBracket C m s j p) •
        matrix (D I (C.e j.succ)) (C.A u.succ) p) :
    (∀ p, ∑ m : Fin 3, signedEntry C σ α β m p •
      matrix (D I (C.e m.succ)) (matrix (D I (C.e s.succ)) (C.A u.succ)) p = P p + N p) ∧
    MatrixLists (nullProducts C) 2 1 P ∧
    MatrixLists (C.family (conn * conn * space.d)) 18 1 N := by
  let f (m : Fin 3) := σ • C.algebra.A m.succ α β
  have hσ' : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> simp
  have hP' : P = fun p => evm I p (contractedPrincipal C.algebra f s u) := by
    rw [hP]
    funext p
    rw [contractedPrincipal,map_sub,C.evm_d]
    simp only [frame_ev]
    rfl
  have hN' : N = fun p => evm I p (contractedBracket C.algebra f s u) := by
    rw [hN]
    funext p
    simp only [contractedBracket,frame_ev,ev_bracketCoeff]
    rfl
  refine ⟨fun p => ?_,?_,?_⟩
  · have h := congrArg (evm I p) (contracted_second C.algebra f s u)
    rw [hP',hN']
    refine Eq.trans ?_ (h.trans (map_add _ _ _))
    simp only [frame_ev]
    rfl
  · rw [hP']
    exact nullMatrix_of_algebra C (contractedPrincipal_list hσ' (fun _ => rfl) s u)
  · rw [hN']
    exact matrixLists_of_algebra C (contractedBracket_list
      (fun m => (space_mat C.algebra m α β).scale hσ') s u)

end Setting

end Curvature.Recovery
