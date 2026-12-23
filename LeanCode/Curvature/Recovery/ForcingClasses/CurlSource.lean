import Curvature.Recovery.ForcingClasses.Tables
import Curvature.Recovery.Lists.Expansion

/-!
# The differentiated signed curl source

Lemma `st:fd178-1:curl`. By the signed expansion the function `□(curl A)_i` is a list over the
derivatives of the divergence table, the other table and the principal products. The first two are
generators (T) of the order one. The principal products are contractions (Q) of the order one, up to
the commutator of the outer derivative in the first type. A word of length `m-1` keeps the lists.
-/

open Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery.ForcingClasses

open Connection (D Mat Setting matrix)
open Generators
open LapseWords (dW)

/-- Lists over a set whose members are lists. -/
theorem lists_bind {M : Type*} {S Q : Set (M → ℝ)} {N K : ℕ} {b c : ℝ} {f : M → ℝ}
    (hf : f ∈ lists S N b) (hc : 0 ≤ c) (hS : ∀ u ∈ S, u ∈ lists Q K c) :
    f ∈ lists Q (N * K) (b * c) :=
  Listed.bind (φ := id) (fun _ _ _ _ => rfl) hf hc hS

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {B : Fin 3 → M → Mat} {m : ℕ} {f : M → ℝ}

/-- The principal products are generators (Q) of the order one, up to products of three factors. -/
theorem null_base (hB : ∀ l α β, SmoothScalar I fun p => B l p α β) (hf : f ∈ nullProducts C) :
    f ∈ lists (contractions C B 1 ∪ productTerms C B 1) (principalCount 1) 1 := by
  have h₁ : 1 ≤ principalCount 1 := by decide
  rcases hf with (⟨α,β,γ,δ,b,l,rfl⟩ | ⟨α,β,γ,δ,b,l,rfl⟩) | ⟨α,β,γ,δ,b,j,l,u,rfl⟩
  · exact (curl_principal hB).1 [b] [] [] α β rfl _ (.inl (.inl (spatialEntry_mem C γ δ l)))
  · exact lists_mono subset_rfl h₁ le_rfl (Listed.of_mem (.inl (.inl
      ⟨[b],[],α,β,rfl,_,.inl (.inl (spatialEntry_mem C γ δ l)),rfl⟩)))
  · exact lists_mono subset_rfl h₁ le_rfl (Listed.of_mem (.inl (.inr
      ⟨[],[],b,j,rfl,_,.inl (spatialEntry_mem C α β u),_,spatialEntry_mem C γ δ l,rfl⟩)))

/-- The signed expansion as a list over any set `Q` which contains the derivatives of the divergence
table, the other table and the principal products as lists of the lengths `K₁`, `K₂` and `K₃`. -/
theorem expansion_lists (hv : C.metric.Vacuum) (hc : C.Coulomb) {Q : Set (M → ℝ)} {K₁ K₂ K₃ : ℕ}
    (h₁ : ∀ u ∈ C.family CurlClasses.divergence, ∀ j, (fun p => C.d u p j) ∈ lists Q K₁ 1)
    (h₂ : ∀ u ∈ C.family CurlClasses.source, u ∈ lists Q K₂ 1)
    (h₃ : ∀ u ∈ nullProducts C, u ∈ lists Q K₃ 1) (i : Fin 3) (α β : Fin 4) :
    (fun p => matrix C.box (C.signedCurl i) p α β) ∈
      lists Q (3 * (6822 * K₁) + 9738 * K₂ + 369 * K₃) 4 := by
  obtain ⟨G,G₀,P,-,-,-,hG,h₀,hP,he⟩ := signed_curl_lists C hv hc i
  have h₄ (j : Fin 3) : (fun p => C.d (fun q => G j q α β) p j) ∈ lists Q (6822 * K₁) 4 :=
    lists_mono subset_rfl le_rfl (by norm_num) (Listed.bind (T := Q) (K := K₁) (β := 1)
      (φ := D I (C.e j.succ)) (fun _ c _ hu => action_sum c fun k =>
        (C.isFamily CurlClasses.divergence).smooth _ (hu k)) (hG j α β) zero_le_one
      fun u hu => h₁ u hu j)
  have h := Listed.add (Listed.add (Listed.sum_fin h₄)
    (lists_mono subset_rfl le_rfl (by norm_num) (lists_bind (h₀ α β) zero_le_one h₂)))
    (lists_mono subset_rfl le_rfl (by norm_num : (2:ℝ) * 1 ≤ 4)
      (lists_bind (hP α β) zero_le_one h₃))
  refine (congrArg (· ∈ lists _ _ 4) (funext fun p => ?_)).mpr h
  rw [he p,Pi.add_apply,Pi.add_apply,Finset.sum_apply p Finset.univ
    (fun j p => C.d (fun q => G j q α β) p j),Matrix.add_apply,Matrix.add_apply,Matrix.sum_apply]
  rfl

/-- The number of terms of the curl source without derivatives. -/
def curlTerms : ℕ := 3 * (6822 * 3) + 9738 + 369 * principalCount 1

/-- The curl source as a list over the generators of the order one. -/
theorem curl_source (hD : GeneratorData C B) (i : Fin 3) (α β : Fin 4) :
    (fun p => matrix C.box (C.signedCurl i) p α β) ∈
      lists (contractions C B 1 ∪ productTerms C B 1) curlTerms 4 := by
  refine lists_mono subset_rfl (by rw [curlTerms]) le_rfl (expansion_lists (K₁ := 3) (K₂ := 1)
    (K₃ := principalCount 1) hD.vacuum hD.coulomb (fun u hu j => ?_) (fun u hu => ?_)
    (fun u hu => null_base hD.smooth hu) i α β)
  · have h := Listed.bind (T := productTerms C B 1) (K := 3) (β := 1) (φ := D I (C.e j.succ))
      (fun _ c _ hu => action_sum c fun k => productTerms_smooth hD.smooth _ _ (hu k))
      (divergence_base (B := B) hu) zero_le_one fun u hu => product_derive hD.smooth hu j
    exact lists_mono subset_union_right le_rfl (mul_one _).le h
  · exact lists_mono subset_union_right le_rfl le_rfl (source_base (B := B) hu)

/-- **Lemma** `st:fd178-1:curl`. Let `|W| = m-1` and `(curl A)_i = ∑ ε_ijl d_j A_l` with
`ε_123 = 1`. Every entry of `d_W □ curl A` is a real combination of at most
`curlTerms * generatorCount m` generators (Q) and (T) of the order `m`, with coefficients of
modulus at most four. -/
theorem signed_curl_word (hD : GeneratorData C B) (W : List (Fin 3)) (hW : W.length + 1 = m)
    (i : Fin 3) (α β : Fin 4) :
    dW C W (fun p => matrix C.box (C.signedCurl i) p α β) ∈
      lists (contractions C B m ∪ productTerms C B m) (curlTerms * generatorCount m) 4 :=
  first_order_word hD.smooth W hW (curl_source hD i α β)

end Curvature.Recovery.ForcingClasses
