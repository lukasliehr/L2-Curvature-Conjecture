import Curvature.Recovery.BoundedLists

/-!
# Bounded lists in a real algebra

The operations of Lemma `st:fd171-1:list-operations` for sums of at most `N` generators with real
coefficients of modulus at most `b`, in a real module or a commutative real algebra. For functions
on a manifold these are the classes `lists S N b`. A sum over any finite index type is a list whose
length is the number of indices, so each operation only has to name its index type. A map that is
linear on the generators and sends each generator to a list of length `K` multiplies the length by
`K`. This covers derivations and the product rule.
-/

open Set
open scoped Pointwise
noncomputable section

namespace Curvature.Recovery

/-- Sums of at most `N` members of `S` with real coefficients of modulus at most `b`. -/
def Listed {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V) (N : ℕ) (b : ℝ) (x : V) : Prop :=
  ∃ (q : ℕ) (c : Fin q → ℝ) (u : Fin q → V), q ≤ N ∧ (∀ h, |c h| ≤ b) ∧ (∀ h, u h ∈ S) ∧
    x = ∑ h, c h • u h

/-- For functions this is the class `𝓛_{N,b}(S)`. -/
theorem mem_lists_iff {M : Type*} {S : Set (M → ℝ)} {N : ℕ} {b : ℝ} {f : M → ℝ} :
    f ∈ lists S N b ↔ Listed S N b f := Iff.rfl

namespace Listed

section Module

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [Fintype ι]
    {S S' : Set V} {T : Set W} {N N' K : ℕ} {b b' β : ℝ} {x y : V}

/-- A sum over a finite type is a list whose length is the number of indices. -/
theorem of_fintype (c : ι → ℝ) (u : ι → V) (hN : Fintype.card ι ≤ N) (hc : ∀ i, |c i| ≤ b)
    (hu : ∀ i, u i ∈ S) : Listed S N b (∑ i, c i • u i) :=
  ⟨Fintype.card ι,c ∘ (Fintype.equivFin ι).symm,u ∘ (Fintype.equivFin ι).symm,hN,fun _ => hc _,
    fun _ => hu _,((Fintype.equivFin ι).symm.sum_comp fun i => c i • u i).symm⟩

theorem mono (h : Listed S N b x) (hS : S ⊆ S') (hN : N ≤ N') (hb : b ≤ b') :
    Listed S' N' b' x := by
  obtain ⟨q,c,u,hq,hc,hu,hx⟩ := h
  exact ⟨q,c,u,hq.trans hN,fun h => (hc h).trans hb,fun h => hS (hu h),hx⟩

theorem zero : Listed S N b (0 : V) :=
  ⟨0,Fin.elim0,Fin.elim0,Nat.zero_le N,fun h => h.elim0,fun h => h.elim0,by simp⟩

theorem of_mem (h : x ∈ S) : Listed S 1 1 x := by
  simpa using of_fintype (N := 1) (b := 1) (fun _ : Fin 1 => (1:ℝ)) (fun _ => x) (by simp)
    (by simp) fun _ => h

/-- **The sum rule**: lengths add, and generators and coefficients may depend on the index. -/
theorem linear {N : ι → ℕ} {β : ι → ℝ} {S : ι → Set V} {x : ι → V} (l : ι → ℝ)
    (h : ∀ i, Listed (S i) (N i) (β i) (x i)) (hb : ∀ i, |l i| * β i ≤ b) :
    Listed (⋃ i, S i) (∑ i, N i) b (∑ i, l i • x i) := by
  choose q c u hq hc hu hx using h
  have he : ∑ i, l i • x i = ∑ a : (i : ι) × Fin (q i), (l a.1 * c a.1 a.2) • u a.1 a.2 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx i,Finset.smul_sum]
    exact Finset.sum_congr rfl fun h _ => smul_smul _ _ _
  rw [he]
  refine of_fintype (fun a : (i : ι) × Fin (q i) => l a.1 * c a.1 a.2) (fun a => u a.1 a.2)
    ?_ ?_ fun a => mem_iUnion.mpr ⟨a.1,hu a.1 a.2⟩
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_sum fun i _ => (Fintype.card_fin _).trans_le (hq i)
  · rintro ⟨i,h⟩
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hc i h) (abs_nonneg _)).trans (hb i)

/-- Sums with a common generator set and a common bound. -/
theorem sum {N : ι → ℕ} {x : ι → V} (h : ∀ i, Listed S (N i) b (x i)) :
    Listed S (∑ i, N i) b (∑ i, x i) := by
  have := linear (b := b) (fun _ => 1) h fun i => by rw [abs_one,one_mul]
  simp only [one_smul] at this
  exact this.mono (iUnion_subset fun _ => subset_rfl) le_rfl le_rfl

theorem sum_fin {k : ℕ} {x : Fin k → V} (h : ∀ i, Listed S N b (x i)) :
    Listed S (k * N) b (∑ i, x i) := (sum h).mono subset_rfl (by simp) le_rfl

theorem add (h : Listed S N b x) (h' : Listed S N' b y) : Listed S (N + N') b (x + y) := by
  have := sum (x := ![x,y]) (N := ![N,N']) (Fin.forall_fin_two.mpr ⟨h,h'⟩)
  rw [Fin.sum_univ_two,Fin.sum_univ_two] at this
  exact this

theorem smul (h : Listed S N b x) (c : ℝ) (hb : |c| * b ≤ b') : Listed S N b' (c • x) := by
  obtain ⟨q,d,u,hq,hd,hu,rfl⟩ := h
  refine ⟨q,fun h => c * d h,u,hq,fun h => ?_,hu,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hd h) (abs_nonneg _)).trans hb
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun h _ => smul_smul _ _ _

theorem neg (h : Listed S N b x) : Listed S N b (-x) := by
  rw [← neg_one_smul ℝ x]
  exact h.smul _ (by simp)

theorem sub (h : Listed S N b x) (h' : Listed S N' b y) : Listed S (N + N') b (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

/-- A map that is linear on lists of generators, with lists of length `K` as values. -/
theorem bind {φ : V → W} (hφ : ∀ (q : ℕ) (c : Fin q → ℝ) (u : Fin q → V), (∀ h, u h ∈ S) →
    φ (∑ h, c h • u h) = ∑ h, c h • φ (u h)) (h : Listed S N b x) (hβ : 0 ≤ β)
    (hT : ∀ u ∈ S, Listed T K β (φ u)) : Listed T (N * K) (b * β) (φ x) := by
  obtain ⟨q,c,u,hq,hc,hu,rfl⟩ := h
  rw [hφ q c u hu]
  refine (linear c (fun h => hT _ (hu h)) fun h => mul_le_mul_of_nonneg_right (hc h) hβ).mono
    (iUnion_subset fun _ => subset_rfl) ?_ le_rfl
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right K hq

/-- A map that is linear on lists of generators and sends generators to generators. -/
theorem image {φ : V → W} (hφ : ∀ (q : ℕ) (c : Fin q → ℝ) (u : Fin q → V), (∀ h, u h ∈ S) →
    φ (∑ h, c h • u h) = ∑ h, c h • φ (u h)) (h : Listed S N b x) (hT : ∀ u ∈ S, φ u ∈ T) :
    Listed T N b (φ x) :=
  (bind hφ h zero_le_one fun u hu => of_mem (hT u hu)).mono subset_rfl (Nat.mul_one N).le
    (mul_one b).le

theorem map (φ : V →ₗ[ℝ] W) (h : Listed S N b x) (hT : ∀ u ∈ S, φ u ∈ T) : Listed T N b (φ x) :=
  h.image (fun _ c u _ => by simp only [map_sum,map_smul]) hT

end Module

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] {S S' : Set B} {N N' : ℕ} {b b' : ℝ} {x y : B}

/-- **The product rule for lists**: lengths and bounds multiply. -/
theorem mul (h : Listed S N b x) (h' : Listed S' N' b' y) :
    Listed (S * S') (N * N') (b * b') (x * y) := by
  obtain ⟨q,c,u,hq,hc,hu,rfl⟩ := h
  obtain ⟨q',c',u',hq',hc',hu',rfl⟩ := h'
  have he : (∑ h, c h • u h) * ∑ h, c' h • u' h =
      ∑ a : Fin q × Fin q', (c a.1 * c' a.2) • (u a.1 * u' a.2) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      smul_mul_smul_comm _ _ _ _
  rw [he]
  refine of_fintype (fun a : Fin q × Fin q' => c a.1 * c' a.2) (fun a => u a.1 * u' a.2) ?_ ?_
    fun a => Set.mul_mem_mul (hu a.1) (hu' a.2)
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul hq hq'
  · rintro ⟨i,j⟩
    rw [abs_mul]
    exact mul_le_mul (hc i) (hc' j) (abs_nonneg _) ((abs_nonneg _).trans (hc i))

/-- Entries of a product of `4 × 4` matrices. -/
theorem matrix_mul {U V : Matrix (Fin 4) (Fin 4) B} (hU : ∀ α β, Listed S N b (U α β))
    (hV : ∀ α β, Listed S' N' b' (V α β)) (α β : Fin 4) :
    Listed (S * S') (4 * N * N') (b * b') ((U * V) α β) := by
  rw [Matrix.mul_apply]
  exact (sum_fin fun γ => (hU α γ).mul (hV γ β)).mono subset_rfl (Nat.mul_assoc 4 N N').ge le_rfl

/-- Entries of a commutator of `4 × 4` matrices, with the generators in the order of the factors. -/
theorem matrix_comm {U V : Matrix (Fin 4) (Fin 4) B} (hU : ∀ α β, Listed S N b (U α β))
    (hV : ∀ α β, Listed S' N' b' (V α β)) (α β : Fin 4) :
    Listed (S * S') (8 * N * N') (b * b') ((U * V - V * U) α β) := by
  have h : (U * V - V * U) α β = (U * V) α β - ∑ γ, U γ β * V α γ := by
    rw [Matrix.sub_apply,Matrix.mul_apply (M := V)]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun γ _ => mul_comm _ _)
  rw [h]
  refine ((matrix_mul hU hV α β).sub (sum_fin fun γ => (hU γ β).mul (hV α γ))).mono subset_rfl
    (le_of_eq ?_) le_rfl
  ring

/-- A map that is linear on lists and obeys the product rule on products of generators. -/
theorem leibniz {φ : B → B} (hφ : ∀ (q : ℕ) (c : Fin q → ℝ) (u : Fin q → B),
    (∀ h, u h ∈ S * S') → φ (∑ h, c h • u h) = ∑ h, c h • φ (u h))
    (hm : ∀ p ∈ S, ∀ r ∈ S', φ (p * r) = φ p * r + p * φ r) (h : Listed (S * S') N b x) :
    Listed (φ '' S * S' ∪ S * φ '' S') (2 * N) b (φ x) := by
  refine (h.bind (K := 2) (β := 1) (T := φ '' S * S' ∪ S * φ '' S') hφ zero_le_one ?_).mono
    subset_rfl (Nat.mul_comm N 2).le (mul_one b).le
  rintro _ ⟨p,hp,r,hr,rfl⟩
  change Listed _ _ _ (φ (p * r))
  rw [hm p hp r hr]
  exact (of_mem (.inl (Set.mul_mem_mul (mem_image_of_mem φ hp) hr))).add
    (of_mem (.inr (Set.mul_mem_mul hp (mem_image_of_mem φ hr))))

theorem der (δ : Derivation ℝ B B) (h : Listed S N b x) : Listed (δ '' S) N b (δ x) :=
  h.map (δ : B →ₗ[ℝ] B) fun _ hu => mem_image_of_mem δ hu

theorem der_mul (δ : Derivation ℝ B B) (h : Listed (S * S') N b x) :
    Listed (δ '' S * S' ∪ S * δ '' S') (2 * N) b (δ x) :=
  h.leibniz (fun _ _ _ _ => (map_sum δ _ _).trans <| Finset.sum_congr rfl fun _ _ =>
      δ.map_smul _ _) fun p _ r _ => by
    rw [δ.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm r]

end Algebra

end Listed

end Curvature.Recovery
