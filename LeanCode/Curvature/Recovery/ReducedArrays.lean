import Curvature.Recovery.ReducedEquation

/-!
# Lengths of the factors in the reduced sources

Bounds for the products in `st:fd176-1:reduced`. The jets of the factors `dA₀`, `Z`, `H`, `U`,
`v`, `dv` and `v_b` have the square sums of the jets of their component arrays. On a slab with
lapse in `[1/2,3/2]` a combination with fixed Laurent coefficients is bounded by the products of
the lengths of its factors, with one constant for each row of the table.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology LaurentPolynomial
noncomputable section

namespace Curvature.Recovery

open Connection (Setting abs_evalAt_le bound bound_nonneg evalAt)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_reindex arrayNorm_sq)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

section Words

variable {β κ κ' : Type*} [Fintype β] [Fintype κ] [Fintype κ'] (W : β → List (Fin 4))

/-- The square sum of the derivatives of a union of two arrays. -/
theorem words_sum (U : M → κ ⊕ κ' → ℝ) (p : M) : arrayNorm (words C W U p) ^ 2 =
    arrayNorm (words C W (fun q a => U q (.inl a)) p) ^ 2 +
      arrayNorm (words C W (fun q a => U q (.inr a)) p) ^ 2 := by
  rw [arrayNorm_sq,arrayNorm_sq,arrayNorm_sq,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Fintype.sum_sum_type _

theorem words_reindex (e : κ' ≃ κ) (U : M → κ → ℝ) (p : M) :
    arrayNorm (words C W (fun q a => U q (e a)) p) = arrayNorm (words C W U p) :=
  arrayNorm_reindex ((Equiv.refl β).prodCongr e) (words C W U p)

end Words

/-- The entries of the factors are those of the component arrays. -/
theorem array_entries (p : M) (l i : Fin 3) (μ ν α β : Fin 4) (z : TemporalIndex) :
    array C .temporal p (l,α,β) = grad C (temporalField C) p (l,(),α,β) ∧
    array C .first p (.inl (.inl (.inl (μ,ν,α,β)))) = curvatureField C p ((μ,ν),α,β) ∧
    array C .first p (.inl (.inl (.inr (i,α,β)))) = time C (spatialField C) p (i,α,β) ∧
    array C .first p (.inl (.inr (l,i,α,β))) = grad C (spatialField C) p (l,i,α,β) ∧
    array C .first p (.inr (l,α,β)) = grad C (temporalField C) p (l,(),α,β) ∧
    array C .conn p (.inl (i,α,β)) = spatialField C p (i,α,β) ∧
    array C .conn p (.inr (α,β)) = temporalField C p ((),α,β) ∧
    array C .tag p (.inl (i,α,β)) = spatialField C p (i,α,β) ∧
    array C .tag p (.inr i) = accelerationField C p i ∧
    array C .vel p z = temporalVector C p z ∧
    array C .dvel p (l,z) = grad C (temporalVector C) p (l,z) ∧
    array C .boost p i = temporalVector C p (.inl i) := by
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,C.ev_a p i,?_,?_,rfl⟩
  · exact congrArg (fun U : Connection.Mat => U α β) (C.evm_F (p := p) μ ν)
  · exact congrFun (vector_value C z) p
  · exact congrArg (fun f => C.d f p l) (vector_value C z)

/-- The words of the length `r`. -/
abbrev jetWords (r : ℕ) (w : Fin r → Fin 3) : List (Fin 4) := (List.ofFn w).map Fin.succ

/-- The square sums of the jets of all factors. -/
theorem array_jets (r : ℕ) (p : M) :
    arrayNorm (jet C r (array C .temporal) p) = arrayNorm (jet C r (grad C (temporalField C)) p) ∧
    arrayNorm (jet C r (array C .first) p) ^ 2 =
      arrayNorm (jet C r (curvatureField C) p) ^ 2 +
      arrayNorm (jet C r (time C (spatialField C)) p) ^ 2 +
      arrayNorm (jet C r (grad C (spatialField C)) p) ^ 2 +
      arrayNorm (jet C r (grad C (temporalField C)) p) ^ 2 ∧
    arrayNorm (jet C r (array C .conn) p) ^ 2 = arrayNorm (jet C r (spatialField C) p) ^ 2 +
      arrayNorm (jet C r (temporalField C) p) ^ 2 ∧
    arrayNorm (jet C r (array C .tag) p) ^ 2 = arrayNorm (jet C r (spatialField C) p) ^ 2 +
      arrayNorm (jet C r (accelerationField C) p) ^ 2 ∧
    array C .vel = temporalVector C ∧ array C .dvel = grad C (temporalVector C) ∧
    arrayNorm (jet C r (array C .boost) p) =
      arrayNorm (jet C r (grad C (lapseField C)) p) := by
  let e : Fin 4 × Fin 4 ≃ Unit × Fin 4 × Fin 4 := (Equiv.punitProd _).symm
  let e' : Fin 3 × Fin 4 × Fin 4 ≃ Fin 3 × Unit × Fin 4 × Fin 4 := (Equiv.refl _).prodCongr e
  let e₂ : Fin 4 × Fin 4 × Fin 4 × Fin 4 ≃ (Fin 4 × Fin 4) × Fin 4 × Fin 4 :=
    (Equiv.prodAssoc _ _ _).symm
  have ha : (fun q i => C.algebra.a i |>.1 q) = accelerationField C :=
    funext fun q => funext fun i => C.ev_a q i
  have hF : (fun q (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) => (C.algebra.F a.1 a.2.1 a.2.2.1
      a.2.2.2).1 q) = fun q a => curvatureField C q (e₂ a) := funext fun q => funext fun a =>
    congrArg (fun U : Connection.Mat => U a.2.2.1 a.2.2.2) (C.evm_F (p := q) a.1 a.2.1)
  have h₀ := words_reindex C (jetWords r) e' (grad C (temporalField C)) p
  have h₁ := words_reindex C (jetWords r) e (temporalField C) p
  have h₂ := words_reindex C (jetWords r) e₂ (curvatureField C) p
  refine ⟨h₀,?_,?_,?_,?_,?_,?_⟩
  · refine (words_sum C (jetWords r) (κ := (_ ⊕ _) ⊕ _) (array C .first) p).trans ?_
    refine congrArg₂ (· + ·) ((words_sum C (jetWords r) (κ := _ ⊕ _) _ p).trans
      (congrArg (· + _) ((words_sum C (jetWords r) _ p).trans ?_))) (congrArg (· ^ 2) h₀)
    refine congrArg (· ^ 2 + _) ((congrArg (fun U => arrayNorm (words C (jetWords r) U p))
      hF).trans h₂)
  · exact (words_sum C (jetWords r) (array C .conn) p).trans (congrArg (_ + · ^ 2) h₁)
  · exact (words_sum C (jetWords r) (array C .tag) p).trans (congrArg (_ + · ^ 2)
      (congrArg (fun U => arrayNorm (words C (jetWords r) U p)) ha))
  · exact funext fun q => funext fun z => congrFun (vector_value C z) q
  · exact funext fun q => funext fun a => congrArg (fun f => C.d f q a.1) (vector_value C a.2)
  · exact words_reindex C (jetWords r) (Equiv.prodUnique (Fin 3) Unit).symm
      (grad C (lapseField C)) p

/-- The bound of a combination by the lengths of the factors of each row. -/
theorem reduced_le {rows : List (List Factor)} (c : Entry rows → ℝ[T;T⁻¹]) {p : M}
    (hp : lapse I g t p ∈ Icc (1/2) (3/2)) : |reduced C c p| ≤
      ∑ k, (∑ a, bound (c ⟨k,a⟩)) * ∏ i, arrayNorm (array C ((rows.get k).get i) p) := by
  rw [reduced,Fintype.sum_sigma]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul,Finset.abs_prod]
  exact mul_le_mul (abs_evalAt_le _ hp) (Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    fun i _ => Real.abs_le_sqrt (Finset.single_le_sum (fun b _ => sq_nonneg _)
      (Finset.mem_univ (a i)))) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (bound_nonneg _)

end Curvature.Recovery
