import Curvature.Connection.Classes.Counted
import Curvature.Connection.Equations.Temporals
import Curvature.Recovery.Lists.Algebra

/-!
# Lists of generators of a frame algebra

The expansions of Lemmas `st:fd171-1:coefficients` to `st:fd171-1:frame` are computed in the frame
algebra of the smooth functions, where frame derivatives are derivations. An entry has a unit list
when it is a sum of at most `N` signed members of a family. The operations record the family and
the length of the result as terms, so that one syntactic test compares the outcome with a table.
The test splits unions, passes derivatives through them and permutes the factors of a product. The
last part transfers the lists to functions on the slab.
-/

open Matrix Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Family FrameAlgebra Mat Setting matD smoothAlgebra evm)
open Connection.Family

deriving instance DecidableEq for Connection.Family

/-! ### Inclusion of families -/

namespace Inclusion

/-- Split a union in the smaller family, also below a derivative or in a product. -/
def splitLeft (f : Family → Family → Bool) : Family → Family → Bool
  | .union S₁ S₂, S' => f S₁ S' && f S₂ S'
  | .d (.union S₁ S₂), S' => f (.d S₁) S' && f (.d S₂) S'
  | .T (.union S₁ S₂), S' => f (.T S₁) S' && f (.T S₂) S'
  | .prod (.union S₁ S₂) S₃, S' => f (.prod S₁ S₃) S' && f (.prod S₂ S₃) S'
  | .prod S₃ (.union S₁ S₂), S' => f (.prod S₃ S₁) S' && f (.prod S₃ S₂) S'
  | .prod S₁ (.prod S₂ S₃), S' => f (.prod (.prod S₁ S₂) S₃) S' ||
      (f (.prod (.prod S₁ S₃) S₂) S' || f (.prod (.prod S₂ S₃) S₁) S')
  | _, _ => false

/-- Choose a side of a union in the larger family. -/
def splitRight (f : Family → Family → Bool) : Family → Family → Bool
  | S, .union S₁ S₂ => f S S₁ || f S S₂
  | _, _ => false

/-- Compare factors and arguments of derivatives. The acceleration is an entry of `A₀`. -/
def pair (f : Family → Family → Bool) : Family → Family → Bool
  | .prod S₁ S₂, .prod S₃ S₄ => f S₁ S₃ && f S₂ S₄ || f S₁ S₄ && f S₂ S₃
  | .d S₁, .d S₂ => f S₁ S₂
  | .T S₁, .T S₂ => f S₁ S₂
  | .accel, .time => true
  | _, _ => false

/-- A syntactic test for the inclusion of two families, with a bound for the depth. -/
def test : ℕ → Family → Family → Bool
  | 0, _, _ => false
  | n + 1, S, S' => decide (S = S') ||
      (splitLeft (test n) S S' || (splitRight (test n) S S' || pair (test n) S S'))

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

private theorem prod_le {S₁ S₂ S₃ S₄ : Family} (h : E.family S₁ ⊆ E.family S₃)
    (h' : E.family S₂ ⊆ E.family S₄) : E.family (.prod S₁ S₂) ⊆ E.family (.prod S₃ S₄) := by
  change E.family (S₁ * S₂) ⊆ E.family (S₃ * S₄)
  rw [E.family_prod,E.family_prod]
  exact Set.mul_subset_mul h h'

private theorem prod_comm (S₁ S₂ : Family) : E.family (.prod S₁ S₂) = E.family (.prod S₂ S₁) := by
  change E.family (S₁ * S₂) = E.family (S₂ * S₁)
  rw [E.family_prod,E.family_prod,mul_comm]

private theorem d_le {S₁ S₂ : Family} (h : E.family S₁ ⊆ E.family S₂) :
    E.family S₁.d ⊆ E.family S₂.d := by
  rw [E.family_d,E.family_d]
  exact fun _ ⟨i,u,hu,hx⟩ => ⟨i,u,h hu,hx⟩

private theorem T_le {S₁ S₂ : Family} (h : E.family S₁ ⊆ E.family S₂) :
    E.family S₁.T ⊆ E.family S₂.T := by
  rw [E.family_T,E.family_T]
  exact Set.image_mono h

private theorem union_le {S₁ S₂ S' : Family} (h : E.family S₁ ⊆ E.family S')
    (h' : E.family S₂ ⊆ E.family S') : E.family (.union S₁ S₂) ⊆ E.family S' := by
  change E.family (S₁ + S₂) ⊆ _
  rw [E.family_union]
  exact union_subset h h'

private theorem splitLeft_sound {f : Family → Family → Bool}
    (hf : ∀ S S', f S S' = true → E.family S ⊆ E.family S') (S S' : Family)
    (h : splitLeft f S S' = true) : E.family S ⊆ E.family S' := by
  unfold splitLeft at h
  split at h
  · rw [Bool.and_eq_true] at h
    exact union_le E (hf _ _ h.1) (hf _ _ h.2)
  · rename_i S₁ S₂
    rw [Bool.and_eq_true] at h
    refine subset_trans (le_of_eq ?_) (union_le E (hf _ _ h.1) (hf _ _ h.2))
    change E.family (S₁ + S₂).d = E.family (S₁.d + S₂.d)
    rw [E.family_union]
    ext x
    simp only [E.family_d,E.family_union,mem_setOf_eq,mem_union,or_and_right,exists_or]
  · rename_i S₁ S₂
    rw [Bool.and_eq_true] at h
    refine subset_trans (le_of_eq ?_) (union_le E (hf _ _ h.1) (hf _ _ h.2))
    change E.family (S₁ + S₂).T = E.family (S₁.T + S₂.T)
    rw [E.family_union,E.family_T,E.family_union,image_union,← E.family_T,← E.family_T]
  · rename_i S₁ S₂ S₃
    rw [Bool.and_eq_true] at h
    refine subset_trans (le_of_eq ?_) (union_le E (hf _ _ h.1) (hf _ _ h.2))
    change E.family ((S₁ + S₂) * S₃) = E.family (S₁ * S₃ + S₂ * S₃)
    simp only [E.family_union,E.family_prod,union_mul]
  · rename_i S₃ S₁ S₂ _
    rw [Bool.and_eq_true] at h
    refine subset_trans (le_of_eq ?_) (union_le E (hf _ _ h.1) (hf _ _ h.2))
    change E.family (S₃ * (S₁ + S₂)) = E.family (S₃ * S₁ + S₃ * S₂)
    simp only [E.family_union,E.family_prod,mul_union]
  · rename_i S₁ S₂ S₃ _
    have h₁ : E.family (.prod S₁ (.prod S₂ S₃)) = E.family (S₁ * S₂ * S₃) := by
      change E.family (S₁ * (S₂ * S₃)) = _
      simp only [E.family_prod,mul_assoc]
    rw [h₁]
    simp only [Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact hf _ _ h
    · refine subset_trans (le_of_eq ?_) (hf _ _ h)
      change _ = E.family (S₁ * S₃ * S₂)
      simp only [E.family_prod,mul_right_comm]
    · refine subset_trans (le_of_eq ?_) (hf _ _ h)
      change _ = E.family (S₂ * S₃ * S₁)
      simp only [E.family_prod]
      rw [mul_assoc,mul_comm]
  · exact absurd h Bool.false_ne_true

private theorem splitRight_sound {f : Family → Family → Bool}
    (hf : ∀ S S', f S S' = true → E.family S ⊆ E.family S') (S S' : Family)
    (h : splitRight f S S' = true) : E.family S ⊆ E.family S' := by
  unfold splitRight at h
  split at h
  · rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact (hf _ _ h).trans E.family_left
    · exact (hf _ _ h).trans E.family_right
  · exact absurd h Bool.false_ne_true

private theorem pair_sound {f : Family → Family → Bool}
    (hf : ∀ S S', f S S' = true → E.family S ⊆ E.family S') (S S' : Family)
    (h : pair f S S' = true) : E.family S ⊆ E.family S' := by
  unfold pair at h
  split at h
  · simp only [Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h | h
    · exact prod_le E (hf _ _ h.1) (hf _ _ h.2)
    · rw [prod_comm]
      exact prod_le E (hf _ _ h.2) (hf _ _ h.1)
  · exact d_le E (hf _ _ h)
  · exact T_le E (hf _ _ h)
  · rintro _ ⟨i,rfl⟩
    exact ⟨(i.succ,0),rfl⟩
  · exact absurd h Bool.false_ne_true

/-- The test is sound in every frame algebra. -/
theorem sound : ∀ (n : ℕ) (S S' : Family), test n S S' = true → E.family S ⊆ E.family S'
  | 0, _, _, h => absurd h Bool.false_ne_true
  | n + 1, S, S', h => by
    simp only [test,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with rfl | h | h | h
    · exact subset_rfl
    · exact splitLeft_sound E (sound n) S S' h
    · exact splitRight_sound E (sound n) S S' h
    · exact pair_sound E (sound n) S S' h

end Inclusion

/-! ### Unit lists -/

section Unit

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- A sum of at most `N` members of a family with coefficients of modulus at most one. -/
def UnitList (S : Family) (N : ℕ) (x : B) : Prop := Listed (E.family S) N 1 x

/-- A matrix whose entries have unit lists. -/
def UnitMat (S : Family) (N : ℕ) (U : Matrix (Fin 4) (Fin 4) B) : Prop :=
  ∀ α β, UnitList E S N (U α β)

variable {E} {S S' : Family} {N N' : ℕ} {x y : B} {U V : Matrix (Fin 4) (Fin 4) B}

namespace UnitList

theorem value (h : S.Index) : UnitList E S 1 (E.value S h) := Listed.of_mem ⟨h,rfl⟩

/-- Compare with a larger family and a larger length by evaluation. -/
theorem into (h : UnitList E S N x) (S' : Family) (N' : ℕ)
    (hS : Inclusion.test 40 S S' = true := by rfl) (hN : N ≤ N' := by norm_num) :
    UnitList E S' N' x := h.mono (Inclusion.sound E 40 S S' hS) hN le_rfl

theorem add (h : UnitList E S N x) (h' : UnitList E S' N' y) :
    UnitList E (S + S') (N + N') (x + y) :=
  (h.mono E.family_left le_rfl le_rfl).add (h'.mono E.family_right le_rfl le_rfl)

theorem neg (h : UnitList E S N x) : UnitList E S N (-x) := Listed.neg h

theorem sub (h : UnitList E S N x) (h' : UnitList E S' N' y) :
    UnitList E (S + S') (N + N') (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem sum {k : ℕ} {f : Fin k → B} (h : ∀ i, UnitList E S N (f i)) :
    UnitList E S (k * N) (∑ i, f i) := Listed.sum_fin h

theorem mul (h : UnitList E S N x) (h' : UnitList E S' N' y) :
    UnitList E (S * S') (N * N') (x * y) := by
  have := Listed.mul h h'
  rwa [mul_one,← E.family_prod] at this

theorem scalar (h : UnitList E S N x) (h' : UnitMat E S' N' U) :
    UnitMat E (S * S') (N * N') (x • U) := fun α β => h.mul (h' α β)

theorem d (h : UnitList E S N x) (i : Fin 3) : UnitList E S.d N (E.d i x) :=
  Listed.map (E.d i : B →ₗ[ℝ] B) h fun u hu => by
    rw [E.family_d]
    exact ⟨i,u,hu,rfl⟩

theorem T (h : UnitList E S N x) : UnitList E S.T N (E.T x) :=
  Listed.map (E.T : B →ₗ[ℝ] B) h fun u hu => by
    rw [E.family_T]
    exact mem_image_of_mem _ hu

theorem d_mul (h : UnitList E (S * S') N x) (i : Fin 3) :
    UnitList E (S.d * S' + S * S'.d) (2 * N) (E.d i x) := by
  rw [UnitList,E.family_prod] at h
  refine (h.der_mul (E.d i)).mono ?_ le_rfl le_rfl
  rw [E.family_union,E.family_prod,E.family_prod,E.family_d,E.family_d]
  exact union_subset_union (Set.mul_subset_mul_right fun _ ⟨u,hu,h⟩ => ⟨i,u,hu,h⟩)
    (Set.mul_subset_mul_left fun _ ⟨u,hu,h⟩ => ⟨i,u,hu,h⟩)

theorem T_mul (h : UnitList E (S * S') N x) :
    UnitList E (S.T * S' + S * S'.T) (2 * N) (E.T x) := by
  rw [UnitList,E.family_prod] at h
  refine (h.der_mul E.T).mono ?_ le_rfl le_rfl
  rw [E.family_union,E.family_prod,E.family_prod,E.family_T,E.family_T]

/-- A real factor in front of a list. -/
theorem scale (h : UnitList E S N x) {c b : ℝ} (hc : |c| ≤ b) : Listed (E.family S) N b (c • x) :=
  h.smul c (by rwa [mul_one])

end UnitList

namespace UnitMat

theorem into (h : UnitMat E S N U) (S' : Family) (N' : ℕ)
    (hS : Inclusion.test 40 S S' = true := by rfl) (hN : N ≤ N' := by norm_num) :
    UnitMat E S' N' U := fun α β => (h α β).into S' N' hS hN

theorem congr (h : UnitMat E S N U) (he : V = U) : UnitMat E S N V := he ▸ h

theorem zero : UnitMat E S 0 (0 : Matrix (Fin 4) (Fin 4) B) := fun _ _ => Listed.zero

theorem add (h : UnitMat E S N U) (h' : UnitMat E S' N' V) :
    UnitMat E (S + S') (N + N') (U + V) := fun α β => (h α β).add (h' α β)

theorem neg (h : UnitMat E S N U) : UnitMat E S N (-U) := fun α β => (h α β).neg

theorem sub (h : UnitMat E S N U) (h' : UnitMat E S' N' V) :
    UnitMat E (S + S') (N + N') (U - V) := fun α β => (h α β).sub (h' α β)

theorem sum {k : ℕ} {f : Fin k → Matrix (Fin 4) (Fin 4) B} (h : ∀ i, UnitMat E S N (f i)) :
    UnitMat E S (k * N) (∑ i, f i) := fun α β => by
  rw [Matrix.sum_apply]
  exact UnitList.sum fun i => h i α β

theorem mul (h : UnitMat E S N U) (h' : UnitMat E S' N' V) :
    UnitMat E (S * S') (4 * N * N') (U * V) := fun α β => by
  have := Listed.matrix_mul h h' α β
  rwa [mul_one,← E.family_prod] at this

theorem lie (h : UnitMat E S N U) (h' : UnitMat E S' N' V) :
    UnitMat E (S * S') (8 * N * N') ⁅U,V⁆ := fun α β => by
  have := Listed.matrix_comm h h' α β
  rwa [mul_one,← E.family_prod] at this

theorem d (h : UnitMat E S N U) (i : Fin 3) : UnitMat E S.d N (matD (E.d i) U) :=
  fun α β => (h α β).d i

theorem T (h : UnitMat E S N U) : UnitMat E S.T N (matD E.T U) := fun α β => (h α β).T

theorem d_mul (h : UnitMat E (S * S') N U) (i : Fin 3) :
    UnitMat E (S.d * S' + S * S'.d) (2 * N) (matD (E.d i) U) := fun α β => (h α β).d_mul i

theorem T_mul (h : UnitMat E (S * S') N U) :
    UnitMat E (S.T * S' + S * S'.T) (2 * N) (matD E.T U) := fun α β => (h α β).T_mul

theorem scale (h : UnitMat E S N U) {c b : ℝ} (hc : |c| ≤ b) (α β : Fin 4) :
    Listed (E.family S) N b ((c • U) α β) := (h α β).scale hc

end UnitMat

variable (E)

theorem space_mat (i : Fin 3) : UnitMat E space 1 (E.A i.succ) :=
  fun α β => UnitList.value (S := space) (i,α,β)
theorem time_mat : UnitMat E time 1 (E.A 0) := fun α β => UnitList.value (S := time) (α,β)
theorem curv_mat (μ ν : Fin 4) : UnitMat E curv 1 (E.F μ ν) :=
  fun α β => UnitList.value (S := curv) (μ,ν,α,β)
theorem conn_mat (μ : Fin 4) : UnitMat E conn 1 (E.A μ) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  exacts [(time_mat E).into conn 1,(space_mat E i).into conn 1]
theorem a_list (i : Fin 3) : UnitList E accel 1 (E.a i) := UnitList.value (S := accel) i
theorem k_list (i j : Fin 3) : UnitList E space 1 (E.k i j) := (space_mat E i j.succ 0).neg
theorem r_list (i l j : Fin 3) : UnitList E space 1 (E.r i l j) := space_mat E i l.succ j.succ
theorem q_list (l j : Fin 3) : UnitList E time 1 (E.q l j) := time_mat E l.succ j.succ

/-- The coefficients `R_l^p` of the time bracket. -/
theorem R_list (l p : Fin 3) : UnitList E conn 2 (E.R l p) :=
  ((k_list E l p).add (q_list E p l)).into conn 2

/-- The coefficients `C_su^p` of the spatial bracket. -/
def bracketCoeff (s u p : Fin 3) : B := E.r s p u - E.r u p s

theorem bracket_list (s u p : Fin 3) : UnitList E space 2 (bracketCoeff E s u p) :=
  ((r_list E s p u).sub (r_list E u p s)).into space 2

end Unit

/-! ### The products `𝒫` in a frame algebra -/

section Null

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The first type `e_b (∑ f_m e_m g_l)`. -/
def nullFirst (α β γ δ : Fin 4) (b l : Fin 3) : B :=
  E.d b (∑ m : Fin 3, E.A m.succ α β * E.d m (E.A l.succ γ δ))

/-- The second type `∑ (e_b f_m) e_m g_l`. -/
def nullSecond (α β γ δ : Fin 4) (b l : Fin 3) : B :=
  ∑ m : Fin 3, E.d b (E.A m.succ α β) * E.d m (E.A l.succ γ δ)

/-- The third type `(e_b f_u) e_j g_l - (e_j f_u) e_b g_l`. -/
def nullThird (α β γ δ : Fin 4) (b j l u : Fin 3) : B :=
  E.d b (E.A u.succ α β) * E.d j (E.A l.succ γ δ) - E.d j (E.A u.succ α β) * E.d b (E.A l.succ γ δ)

/-- The family `𝒫` in a frame algebra. -/
def nullSet : Set B :=
  {x | ∃ (α β γ δ : Fin 4) (b l : Fin 3), nullFirst E α β γ δ b l = x} ∪
    {x | ∃ (α β γ δ : Fin 4) (b l : Fin 3), nullSecond E α β γ δ b l = x} ∪
    {x | ∃ (α β γ δ : Fin 4) (b j l u : Fin 3), nullThird E α β γ δ b j l u = x}

theorem null_first (α β γ δ : Fin 4) (b l : Fin 3) :
    Listed (nullSet E) 1 1 (nullFirst E α β γ δ b l) :=
  Listed.of_mem (.inl (.inl ⟨α,β,γ,δ,b,l,rfl⟩))
theorem null_second (α β γ δ : Fin 4) (b l : Fin 3) :
    Listed (nullSet E) 1 1 (nullSecond E α β γ δ b l) :=
  Listed.of_mem (.inl (.inr ⟨α,β,γ,δ,b,l,rfl⟩))
theorem null_third (α β γ δ : Fin 4) (b j l u : Fin 3) :
    Listed (nullSet E) 1 1 (nullThird E α β γ δ b j l u) :=
  Listed.of_mem (.inr ⟨α,β,γ,δ,b,j,l,u,rfl⟩)

end Null

/-! ### Transfer to a setting -/

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) {S : Family} {N : ℕ} {b : ℝ}

/-- Lists of generators of the smooth algebra are lists of functions. -/
theorem lists_of_algebra {x : smoothAlgebra I M} (h : Listed (C.algebra.family S) N b x) :
    x.1 ∈ lists (C.family S) N b :=
  h.map (smoothAlgebra I M).val.toLinearMap fun u hu => by
    rw [C.family_image]
    exact mem_image_of_mem _ hu

/-- Lists of null products of the smooth algebra are lists of functions. -/
theorem nullLists_of_algebra {x : smoothAlgebra I M} (h : Listed (nullSet C.algebra) N b x) :
    x.1 ∈ lists (nullProducts C) N b := by
  refine h.map (smoothAlgebra I M).val.toLinearMap ?_
  have hd (i : Fin 3) (f : smoothAlgebra I M) (p : M) :
      (C.algebra.d i f).1 p = C.d f.1 p i := C.ev_d p i f
  have hs (f : Fin 3 → smoothAlgebra I M) (p : M) : (∑ m, f m).1 p = ∑ m, (f m).1 p :=
    map_sum (Connection.ev I p) f Finset.univ
  rintro _ ((⟨α,β,γ,δ,j,l,rfl⟩ | ⟨α,β,γ,δ,j,l,rfl⟩) | ⟨α,β,γ,δ,j,m,l,u,rfl⟩)
  · refine .inl (.inl ⟨α,β,γ,δ,j,l,funext fun p => (hd _ _ p).trans ?_⟩)
    exact congrArg (fun f => C.d f p j) (funext fun q => hs _ q)
  · exact .inl (.inr ⟨α,β,γ,δ,j,l,funext fun p => hs (fun m => C.algebra.d j
      (C.algebra.A m.succ α β) * C.algebra.d m (C.algebra.A l.succ γ δ)) p⟩)
  · exact .inr ⟨α,β,γ,δ,j,m,l,u,rfl⟩

theorem matrixLists_of_algebra {U : Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)}
    (h : ∀ α β, Listed (C.algebra.family S) N b (U α β)) :
    MatrixLists (C.family S) N b fun p => evm I p U := fun α β => lists_of_algebra C (h α β)

theorem nullMatrix_of_algebra {U : Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)}
    (h : ∀ α β, Listed (nullSet C.algebra) N b (U α β)) :
    MatrixLists (nullProducts C) N b fun p => evm I p U := fun α β => nullLists_of_algebra C (h α β)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Matrices with entries in the smooth algebra are smooth. -/
theorem smooth_evm (U : Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)) (α β : Fin 4) :
    SmoothScalar I fun p => evm I p U α β := (U α β).2

theorem ev_bracketCoeff (s u p : Fin 3) (z : M) :
    Connection.ev I z (bracketCoeff C.algebra s u p) = spatialBracket C s u p z := rfl

end Setting

end Curvature.Recovery
