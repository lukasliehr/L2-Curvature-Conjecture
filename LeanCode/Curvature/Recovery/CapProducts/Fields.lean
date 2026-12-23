import Curvature.Recovery.CapProducts.Definition
import Curvature.Recovery.Order.SpatialIdentity
import Curvature.Connection.Classes.TemporalBound

/-!
# The connection fields as combinations of independent entries

Preparation for Lemmas `st:fd177-1:connection-sources`, `st:fd177-1:potential-sources` and
`st:fd177-1:word-sources`. The frame derivatives, the normal derivative and the leaf Laplacian act
on combinations of smooth functions. Every entry of a connection matrix, of its first derivatives
or of the second fundamental form, the acceleration and the bracket coefficients is a combination
of independent lowered entries, with the budget given by the number of its summands.
-/

open Filter Module Set
open scoped ContDiff Manifold Pointwise Topology
noncomputable section

namespace Curvature.Recovery.CapProducts

open Connection (D Mat Setting Skew action_linear comm ev ev_apply lower matrix sign smoothAlgebra)
open Connection.Words (composite ofFrame ofFrame_lap)
open Recovery.SpatialSource (lapLinear lap_linear)
open Strategy (Pair)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-! ### Operators on combinations -/

section Operators

variable {S T S' T' : Set (M → ℝ)} {k k' : ℝ} {F : M → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
theorem sum_smul_eq {n : ℕ} (c : Fin n → ℝ) (u : Fin n → M → ℝ) :
    (∑ h, c h • u h) = fun x => ∑ h, c h * u h x := funext fun x => by
  rw [Finset.sum_apply]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A combination of smooth functions is smooth. -/
theorem Combo.smooth (h : Combo S k F) (hS : ∀ u ∈ S, SmoothScalar I u) : SmoothScalar I F := by
  obtain ⟨n,c,u,hu,-,rfl⟩ := h
  rw [sum_smul_eq]
  exact SmoothScalar.sum _ fun h => (SmoothScalar.constant (c h)).mul (hS _ (hu h))

omit [FiniteDimensional ℝ E] in
/-- A directional derivative of a combination. -/
theorem Combo.directional (h : Combo S k F) (hS : ∀ u ∈ S, SmoothScalar I u)
    (Y : ∀ p : M, TangentSpace I p) (hk : 0 ≤ k') (hT : ∀ u ∈ S, Combo T k' (D I Y u)) :
    Combo T (k * k') (D I Y F) :=
  h.bind (fun n c u hu => by
    funext x
    rw [sum_smul_eq,action_linear Finset.univ c (fun i => hS _ (hu i)) x,sum_smul_eq]) hk hT

/-- The leaf Laplacian is linear on smooth functions. -/
theorem lap_sum {n : ℕ} (c : Fin n → ℝ) {u : Fin n → M → ℝ} (hu : ∀ h, SmoothScalar I (u h)) :
    C.lap (fun q => ∑ h, c h * u h q) = fun p => ∑ h, c h * C.lap (u h) p := by
  let F (h : Fin n) : smoothAlgebra I M := ⟨u h,hu h⟩
  have h₀ : (∑ h, c h • F h).1 = fun q => ∑ h, c h * u h q := funext fun q => by
    rw [← ev_apply,map_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [map_smul]; rfl
  funext p
  have hl (f : smoothAlgebra I M) :
      ev I p (lapLinear (ofFrame C.algebra) f) = C.lap f.1 p := by
    rw [← lap_linear,ofFrame_lap]
    exact C.ev_lap p f
  have h := congrArg (ev I p) (map_sum (lapLinear (ofFrame C.algebra)) (fun h => c h • F h)
    Finset.univ)
  rw [hl,h₀,map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul,map_smul,hl]
  rfl

theorem lap_const_mul (c : ℝ) {u : M → ℝ} (hu : SmoothScalar I u) :
    C.lap (fun q => c * u q) = fun p => c * C.lap u p := by
  have h := lap_sum C (fun _ : Fin 1 => c) (u := fun _ => u) fun _ => hu
  simpa only [Finset.univ_unique,Finset.sum_singleton] using h

/-- The leaf Laplacian of a combination. -/
theorem Combo.lap (h : Combo S k F) (hS : ∀ u ∈ S, SmoothScalar I u) (hk : 0 ≤ k')
    (hT : ∀ u ∈ S, Combo T k' (C.lap u)) : Combo T (k * k') (C.lap F) :=
  h.bind (fun n c u hu => by
    rw [sum_smul_eq,lap_sum C c fun i => hS _ (hu i),sum_smul_eq]) hk hT

omit [TopologicalSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ChartedSpace H M] in
/-- A constant sign does not change the budget. -/
theorem Combo.sign_mul (h : Combo S k F) (α : Fin 4) : Combo S k fun p => sign α * F p := by
  have h' := h.smul (sign α)
  rw [abs_sign,one_mul] at h'
  exact h'

end Operators

/-! ### Words on entries -/

section Entries

variable {κ : Type*} {U : M → κ → ℝ} {p : ℕ} {k : ℝ} {F : M → ℝ}

local notation "𝓔" => entries I (slabFrame C)

theorem slab_entries_smooth (hU : SmoothArray I U) : ∀ f ∈ 𝓔 p U, SmoothScalar I f :=
  entries_smooth (slabFrame_smooth C) hU

theorem entries_d {f : M → ℝ} (hf : f ∈ 𝓔 p U) (i : Fin 3) : D I (C.e i.succ) f ∈ 𝓔 (p + 1) U :=
  entries_word hf [i]

/-- Words of length `p+1` on `U` are words of length `p` on `dU`. -/
theorem entries_grad : 𝓔 (p + 1) U = 𝓔 p (grad C U) := by
  ext f
  simp only [mem_entries]
  constructor
  · rintro ⟨W,b,h,rfl⟩
    rcases List.eq_nil_or_concat W with rfl | ⟨V,i,rfl⟩
    · simp at h
    · refine ⟨V,(i,b),by simpa using h,?_⟩
      rw [List.concat_eq_append,Connection.Words.composite_append]
      rfl
  · rintro ⟨W,⟨i,b⟩,rfl,rfl⟩
    refine ⟨W ++ [i],b,by simp,?_⟩
    rw [Connection.Words.composite_append]
    rfl

variable {C} in
/-- A spatial derivative of a combination of entries. -/
theorem Combo.d (h : Combo (𝓔 p U) k F) (hU : SmoothArray I U) (i : Fin 3) :
    Combo (𝓔 (p + 1) U) k (D I (C.e i.succ) F) := by
  have h' := h.directional (slab_entries_smooth C hU) (C.e i.succ) zero_le_one fun u hu =>
    Combo.of_mem (entries_d C hu i)
  rwa [mul_one] at h'

variable {C} in
/-- The normal derivative of a combination of entries of order zero. -/
theorem Combo.T (h : Combo (𝓔 0 U) k F) (hU : SmoothArray I U) :
    Combo (𝓔 0 (time C U)) k (C.T F) := by
  have h' := h.directional (slab_entries_smooth C hU) (C.e 0) (T := 𝓔 0 (time C U)) zero_le_one
    fun u hu => by
      obtain ⟨W,b,hW,rfl⟩ := mem_entries.mp hu
      obtain rfl := List.length_eq_zero_iff.mp hW
      exact Combo.of_mem (value_mem (U := time C U) b)
  rwa [mul_one] at h'

variable {C} in
/-- A spatial derivative of a product of two entries of order zero. -/
theorem Combo.d_product (h : Combo (𝓔 0 U * 𝓔 0 U) k F) (hU : SmoothArray I U) (i : Fin 3) :
    Combo (𝓔 0 U * 𝓔 1 U) (k * 2) (D I (C.e i.succ) F) := by
  have hs := slab_entries_smooth C hU (p := 0)
  refine h.directional ?_ (C.e i.succ) (by norm_num) ?_
  · rintro _ ⟨u,hu,v,hv,rfl⟩
    exact (hs u hu).mul (hs v hv)
  · rintro _ ⟨u,hu,v,hv,rfl⟩
    have he : D I (C.e i.succ) (u * v) = v * D I (C.e i.succ) u + u * D I (C.e i.succ) v :=
      funext fun q => (Connection.action_mul (hs u hu) (hs v hv) q).trans <| by
        simp only [Pi.add_apply,Pi.mul_apply]
        ring
    change Combo _ _ (D I (C.e i.succ) (u * v))
    rw [he,show (2:ℝ) = 1 + 1 by norm_num]
    exact (Combo.of_mem (mul_mem_mul hv (entries_d C hu i))).add
      (Combo.of_mem (mul_mem_mul hu (entries_d C hv i)))

end Entries

/-! ### The fields -/

section Fields

variable (B : Cartan.Potential I M)

local notation "𝓔" => entries I (slabFrame C)

theorem A_combo (i : Fin 3) (α β : Fin 4) :
    Combo (𝓔 0 (spaceArray C)) 1 fun p => C.A i.succ p α β := by
  have h (a : Pair) : (fun p => lower (C.A i.succ p) a.val.1 a.val.2) ∈ 𝓔 0 (spaceArray C) :=
    value_mem (U := spaceArray C) (i,a)
  exact mixed_combo (U := C.A i.succ) (fun p => C.skew p _) h α β

theorem A₀_combo (α β : Fin 4) : Combo (𝓔 0 (timeArray C)) 1 fun p => C.A 0 p α β := by
  have h (a : Pair) : (fun p => lower (C.A 0 p) a.val.1 a.val.2) ∈ 𝓔 0 (timeArray C) :=
    value_mem (U := timeArray C) ((),a)
  exact mixed_combo (U := C.A 0) (fun p => C.skew p _) h α β

theorem F_combo (μ ν α β : Fin 4) : Combo (𝓔 0 (curvatureField C)) 1 fun p => C.F μ ν p α β :=
  .of_mem (value_mem (U := curvatureField C) ((μ,ν),α,β))

theorem B_combo (i : Fin 3) (α β : Fin 4) :
    Combo (𝓔 0 (upper B.B)) 1 fun p => B.B i p α β := by
  have h (a : Pair) : (fun p => lower (B.B i p) a.val.1 a.val.2) ∈ 𝓔 0 (upper B.B) :=
    value_mem (U := upper B.B) (i,a)
  exact mixed_combo (U := B.B i) (B.skew i) h α β

theorem dA_combo (j i : Fin 3) (α β : Fin 4) :
    Combo (𝓔 1 (spaceArray C)) 1 (D I (C.e j.succ) fun q => C.A i.succ q α β) :=
  (A_combo C i α β).d (spaceArray_smooth C) j

theorem dA₀_combo (j : Fin 3) (α β : Fin 4) :
    Combo (𝓔 1 (timeArray C)) 1 (D I (C.e j.succ) fun q => C.A 0 q α β) :=
  (A₀_combo C α β).d (timeArray_smooth C) j

theorem TA_combo (i : Fin 3) (α β : Fin 4) :
    Combo (𝓔 0 (spaceRate C)) 1 (C.T fun q => C.A i.succ q α β) :=
  (A_combo C i α β).T (spaceArray_smooth C)

theorem V_combo (i : Fin 3) (α β : Fin 4) :
    Combo (𝓔 0 (rateArray C B)) 1 (C.T fun q => B.B i q α β) :=
  (B_combo C B i α β).T (potential_smooth B)

theorem f_combo (j i : Fin 3) (α β : Fin 4) :
    Combo (𝓔 0 (gradArray C B)) 1 (D I (C.e j.succ) fun q => B.B i q α β) := by
  have h := (B_combo C B i α β).d (potential_smooth B) j
  rwa [entries_grad] at h

/-! ### Coefficients -/

theorem k_combo (i j : Fin 3) : Combo (𝓔 0 (spaceArray C)) 1 (C.k i j) := by
  have h := (A_combo C i 0 j.succ).neg
  have he : (-fun p => C.A i.succ p 0 j.succ) = C.k i j := funext fun p => by
    rw [Pi.neg_apply,(C.boost_entries p i j).1,neg_neg]
  rwa [he] at h

theorem a_combo (i : Fin 3) : Combo (𝓔 0 (timeArray C)) 1 (C.a i) := by
  have he : (fun p => C.A 0 p 0 i.succ) = C.a i := funext fun p => (C.boost_entries p i i).2.2.1
  exact he ▸ A₀_combo C 0 i.succ

theorem r_combo (i l j : Fin 3) : Combo (𝓔 0 (spaceArray C)) 1 fun p => C.r i p l j :=
  A_combo C i l.succ j.succ

theorem q_combo (l j : Fin 3) : Combo (𝓔 0 (timeArray C)) 1 fun p => C.q p l j :=
  A₀_combo C l.succ j.succ

/-- The entries of `(A,A₀)` of order zero. -/
def lowEntries : Set (M → ℝ) := 𝓔 0 (spaceArray C) ∪ 𝓔 0 (timeArray C)

theorem R_combo (i l : Fin 3) : Combo (lowEntries C) 2 (C.R i l) := by
  rw [show (2:ℝ) = 1 + 1 by norm_num]
  exact ((k_combo C i l).mono subset_union_left le_rfl).add
    ((q_combo C l i).mono subset_union_right le_rfl)

theorem beta_combo (l : Fin 3) : Combo (𝓔 0 (spaceArray C)) 3 (C.beta l) := by
  have h := Combo.sum_const fun i : Fin 3 => r_combo C i l i
  have he : (∑ i, fun p => C.r i p l i) = C.beta l := funext fun p => Finset.sum_apply p _ _
  rw [he] at h
  exact h.mono Subset.rfl (by norm_num)

theorem bracket_combo (j m l : Fin 3) : Combo (𝓔 0 (spaceArray C)) 2 (C.bracketEntry j m l) := by
  rw [show (2:ℝ) = 1 + 1 by norm_num]
  exact (r_combo C j l m).sub (r_combo C m l j)

variable {C} in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
/-- An entry of a commutator of two matrices has eight products. -/
theorem comm_combo {S : Set (M → ℝ)} {U V : M → Mat} {T : Set (M → ℝ)}
    (hU : ∀ α β, Combo S 1 fun p => U p α β) (hV : ∀ α β, Combo T 1 fun p => V p α β)
    (α β : Fin 4) : Combo (S * T) 8 fun p => comm (U p) (V p) α β := by
  have h (γ : Fin 4) : Combo (S * T) 2 ((fun p => U p α γ * V p γ β) -
      fun p => V p α γ * U p γ β) := by
    have h₁ := (hU α γ).mul (hV γ β)
    have h₂ := (hU γ β).mul (hV α γ)
    rw [mul_one] at h₁ h₂
    have he : (fun p => V p α γ * U p γ β) = (fun p => U p γ β) * fun p => V p α γ :=
      funext fun p => mul_comm _ _
    rw [he,show (2:ℝ) = 1 + 1 by norm_num]
    exact h₁.sub h₂
  have hs := Combo.sum_const h
  have he : (∑ γ, ((fun p => U p α γ * V p γ β) - fun p => V p α γ * U p γ β)) =
      fun p => comm (U p) (V p) α β := funext fun p => by
    change _ = (U p * V p - V p * U p) α β
    rw [Finset.sum_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,
      ← Finset.sum_sub_distrib]
    rfl
  rw [he] at hs
  exact hs.mono Subset.rfl (by norm_num)

end Fields

end Curvature.Recovery.CapProducts
