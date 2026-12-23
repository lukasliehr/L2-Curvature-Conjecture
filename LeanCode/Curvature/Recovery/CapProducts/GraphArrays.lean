import Curvature.Recovery.CapProducts.WordCommutator
import Curvature.Recovery.Order.ScalarArrays
import Curvature.Recovery.TimeWord.Single

/-!
# The graph arrays of a word on the potential

Preparation for Lemma `st:fd177-1:graph-norms`. For a word `W` of length `m` the arrays `∇² d_W B`,
`∇ T d_W B` and `d d_W B` have the frame components `e_i e_k d_W B - ∑ r_i^l_k e_l d_W B`,
`e_i T d_W B` and `e_i d_W B`. Their leading parts are entries of `d^(m+2) B`, `d^(m+1) TB` and
`d^(m+1) B`. The rotation corrections and the derivative of `T d_W B - d_W TB` belong to `𝒬_m`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Pointwise Topology
noncomputable section

namespace Curvature.Recovery.CapProducts

open Connection (D Level Setting action_add)
open DivCurl (arrayNorm arrayNorm_sq)
open Green (covectorLength)
open Harmonic (X)
open LapseWords (Term)
open Strategy (Pair)
open TimeWord (lapseProducts products_derive shiftProducts time_word wordCount)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) (B : Cartan.Potential I M) {κ : Type*}

local notation "𝓔" => entries I (slabFrame C)

/-! ### The arrays -/

/-- The array `d_W U` of the derivatives of all entries along one word. -/
def wordArray (W : List (Fin 3)) (U : M → κ → ℝ) (p : M) (b : κ) : ℝ :=
  LapseWords.dW C W (fun q => U q b) p

/-- The frame components of the covariant Hessians `∇²` of the entries on the leaves. -/
def hessianArray (U : M → κ → ℝ) (p : M) (a : Fin 3 × Fin 3 × κ) : ℝ :=
  C.spatialHessian (fun q => U q a.2.2) a.1 a.2.1 p

variable {C} in
theorem wordArray_smooth {U : M → κ → ℝ} (hU : SmoothArray I U) (W : List (Fin 3)) :
    SmoothArray I (wordArray C W U) := fun b => dW_smooth C W (hU b)

section Leaf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N] {s : ℝ}
  {j : N → M} (L : Level I 𝓘(ℝ,X) t s j) [Fintype κ] {U : M → κ → ℝ}

/-- The length of `hessianArray` is the intrinsic length of the covariant Hessians of the entries
on the leaf. -/
theorem hessianArray_length (hU : SmoothArray I U) (x : N) :
    arrayNorm (hessianArray C U (j x)) ^ 2 = ∑ b, (C.spatial L).tensorNorm (Tensor.hessian
      Initial.basis (C.spatial L).toSmoothMetric (fun y => U (j y) b) x) ^ 2 := by
  simp only [hessian_length C L (hU _) x,arrayNorm_sq,Fintype.sum_prod_type]
  have h (f : Fin 3 → Fin 3 → κ → ℝ) : ∑ i, ∑ k, ∑ b, f i k b = ∑ b, ∑ i, ∑ k, f i k b := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset κ))
      (t := (Finset.univ : Finset (Fin 3)))]
    exact Finset.sum_comm
  refine (h _).trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_)
  rw [Fintype.sum_unique]
  rfl

include L in
/-- The length of `grad` is the intrinsic length of the differentials of the entries on the leaf. -/
theorem gradient_length (hU : SmoothArray I U) (x : N) : arrayNorm (grad C U (j x)) ^ 2 =
    ∑ b, covectorLength (inducedField 𝓘(ℝ,X) I j g) (mvfderiv 𝓘(ℝ,X) fun y => U (j y) b) x ^ 2 := by
  simp only [length_restrict C L (hU _) x,arrayNorm_sq,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_unique]
  rfl

end Leaf

/-! ### The time commutator -/

variable {C B} {m : ℕ} {f F : M → ℝ}

/-- The product `∏ d^(r_ν) a` of the coefficients in the time commutator. -/
theorem coefficient_combo (x : Term) : Combo
    (slabProducts C B x.length 0 (x.map fun y => y.1.length + 1).sum) 1
      fun p => (x.map fun y => LapseWords.dW C y.1 (C.a y.2) p).prod := by
  induction x with
  | nil =>
    exact Combo.of_mem ⟨fun _ => ⟨false,0⟩,fun _ _ => 1,fun a => a.elim0,by simp,by simp,by simp⟩
  | cons y x ih =>
    have h := (a_combo C y.2).dW (timeArray_smooth C) y.1
    rw [zero_add] at h
    have h' := ((h.mono (fun u hu => products_first (P := sourceArray C)
      (time_entries (B := B) hu)) le_rfl).mul ih).mono products_mul_subset (mul_one 1).le
    rw [List.length_cons,List.map_cons,List.sum_cons,add_comm x.length]
    have he : (fun p => ((y :: x).map fun y => LapseWords.dW C y.1 (C.a y.2) p).prod) =
        LapseWords.dW C y.1 (C.a y.2) *
          fun p => (x.map fun y => LapseWords.dW C y.1 (C.a y.2) p).prod := funext fun p => by
      rw [List.map_cons,List.prod_cons]
      rfl
    rw [he]
    exact h'

/-- The products of the time commutator of weight `m+1` belong to `𝒬_m` when the words of length
`k ≥ 1` on `f` have the weight `k` and the words of length `k` on `Tf` the weight `k+1`. -/
theorem time_products_combo
    (h₀ : ∀ S : List (Fin 3), 1 ≤ S.length → LapseWords.dW C S f ∈ slabProducts C B 1 0 S.length)
    (h₁ : ∀ S : List (Fin 3),
      LapseWords.dW C S (C.T f) ∈ slabProducts C B 1 0 (S.length + 1))
    (hF : F ∈ lapseProducts C (m + 1) f ∪ shiftProducts C (m + 1) f) :
    Combo (slabQuadratic C B m) 2 F := by
  rcases hF with ⟨x,V,hx,hn,rfl⟩ | ⟨x,U,V,l,j,b,hV,hn,rfl⟩
  · have h := ((coefficient_combo (B := B) x).mul (Combo.of_mem (h₁ V))).mono products_mul_subset
      (mul_one 1).le
    refine h.mono (fun u hu => ?_) (by norm_num)
    have e : (x.map fun y => y.1.length + 1).sum + (V.length + 1) = m + 2 := by omega
    exact mem_quadratic (e ▸ hu) (by omega) (by norm_num)
  · have hR : Combo (slabProducts C B 1 0 (U.length + 1)) (2 * 1)
        (LapseWords.dW C U (C.R l j)) := by
      refine (R_combo C l j).word (slabFrame_smooth C) ?_ U zero_le_one ?_
      · rintro u (hu | hu)
        · exact slab_entries_smooth C (spaceArray_smooth C) u hu
        · exact slab_entries_smooth C (timeArray_smooth C) u hu
      · rintro u (hu | hu)
        · have h := entries_word hu U
          rw [zero_add] at h
          exact Combo.of_mem (products_first (space_entries h))
        · have h := entries_word hu U
          rw [zero_add] at h
          exact Combo.of_mem (products_first (time_entries h))
    have h₂ := ((coefficient_combo (B := B) x).mul hR).mono products_mul_subset
      (K' := 2) (by norm_num)
    have h₃ := (h₂.mul (Combo.of_mem (h₀ V (by omega)))).mono products_mul_subset (mul_one 2).le
    refine h₃.mono (fun u hu => ?_) le_rfl
    have e : (x.map fun y => y.1.length + 1).sum + (U.length + 1) + V.length = m + 2 := by omega
    exact mem_quadratic (e ▸ hu) (by omega) (by norm_num)

/-- The budget of the derivative of the time commutator with a word of length `m`. -/
def defectBudget (m : ℕ) : ℝ := (wordCount m * (m + 1) : ℕ) * 2

theorem defectBudget_nonneg (m : ℕ) : 0 ≤ defectBudget m := by
  rw [defectBudget]
  positivity

theorem time_defect_combo (hf : SmoothScalar I f)
    (h₀ : ∀ S : List (Fin 3), 1 ≤ S.length → LapseWords.dW C S f ∈ slabProducts C B 1 0 S.length)
    (h₁ : ∀ S : List (Fin 3),
      LapseWords.dW C S (C.T f) ∈ slabProducts C B 1 0 (S.length + 1))
    (W : List (Fin 3)) (hW : W.length = m) (i : Fin 3) :
    Combo (slabQuadratic C B m) (defectBudget m) (D I (C.e i.succ) fun p =>
      C.T (LapseWords.dW C W f) p - LapseWords.dW C W (C.T f) p) := by
  have h := products_derive (C := C) hf (time_word (C := C) hf W) i
  rw [hW] at h
  exact ((Combo.of_lists zero_le_one h).trans zero_le_two fun F hF =>
    time_products_combo h₀ h₁ hF).mono Subset.rfl (by rw [mul_one]; exact le_rfl)

/-! ### The three arrays -/

/-- The words on an entry of `B` as factors of the classes. -/
theorem potential_word (b : Fin 3 × Pair) (S : List (Fin 3)) (hS : 1 ≤ S.length) :
    LapseWords.dW C S (fun q => upper B.B q b) ∈ slabProducts C B 1 0 S.length := by
  have hw := word_mem (J := I) (e := slabFrame C) (U := upper B.B) S b
  obtain ⟨m,hm⟩ : ∃ m, S.length = m + 1 := ⟨S.length - 1,by omega⟩
  rw [hm,entries_grad] at hw
  rw [hm]
  exact products_first (grad_entries hw)

theorem rate_word (b : Fin 3 × Pair) (S : List (Fin 3)) :
    LapseWords.dW C S (C.T fun q => upper B.B q b) ∈ slabProducts C B 1 0 (S.length + 1) :=
  products_first (rate_entries (word_mem (U := rateArray C B) S b))

variable [Fintype κ]

theorem gradient_word_represented (U : M → κ → ℝ) (W : List (Fin 3)) (hW : W.length = m) :
    Represented (𝓔 (m + 1) U) (Fintype.card (Fin 3 × κ) * 1) (grad C (wordArray C W U)) := by
  refine .of_entries fun ⟨i,b⟩ => Combo.of_mem ?_
  have h := word_mem (J := I) (e := slabFrame C) (U := U) (i :: W) b
  rwa [List.length_cons,hW] at h

variable (B) in
theorem hessian_word_represented (W : List (Fin 3)) (hW : W.length = m) :
    Represented (slabQuadratic C B m ∪ 𝓔 (m + 2) (upper B.B))
      (Fintype.card (Fin 3 × Fin 3 × Fin 3 × Pair) * (1 + 3))
        (hessianArray C (wordArray C W (upper B.B))) := by
  refine .of_entries fun ⟨i,k,b⟩ => ?_
  have h₁ : Combo (𝓔 (m + 2) (upper B.B)) 1
      (LapseWords.dW C (i :: k :: W) fun q => upper B.B q b) := Combo.of_mem (by
    have h := word_mem (J := I) (e := slabFrame C) (U := upper B.B) (i :: k :: W) b
    rwa [List.length_cons,List.length_cons,hW] at h)
  have h₂ : Combo (slabQuadratic C B m) (Fintype.card (Fin 3) * 1) (∑ l : Fin 3,
      (fun p => C.r i p l k) * LapseWords.dW C (l :: W) fun q => upper B.B q b) := by
    refine Combo.sum_const fun l => ?_
    have h := ((r_combo C i l k).mono (fun u hu => products_first (Φ := connectionArray C B)
      (P := sourceArray C) (space_entries hu)) le_rfl).mul
        (Combo.of_mem (potential_word (C := C) (B := B) b (l :: W) (by simp)))
    refine (h.mono products_mul_subset (mul_one 1).le).mono (fun u hu => ?_) le_rfl
    have e : 0 + 1 + (l :: W).length = m + 2 := by
      rw [List.length_cons]
      omega
    exact mem_quadratic (e ▸ hu) le_rfl (by norm_num)
  have he : (fun p => hessianArray C (wordArray C W (upper B.B)) p (i,k,b)) =
      (LapseWords.dW C (i :: k :: W) fun q => upper B.B q b) - ∑ l : Fin 3,
        (fun p => C.r i p l k) * LapseWords.dW C (l :: W) fun q => upper B.B q b :=
    funext fun p => by
      rw [Pi.sub_apply,Finset.sum_apply]
      rfl
  rw [he]
  exact ((h₁.mono subset_union_right le_rfl).sub (h₂.mono subset_union_left le_rfl)).mono
    Subset.rfl (by norm_num)

variable (B) in
theorem time_word_represented (W : List (Fin 3)) (hW : W.length = m) :
    Represented (slabQuadratic C B m ∪ 𝓔 (m + 1) (rateArray C B))
      (Fintype.card (Fin 3 × Fin 3 × Pair) * (1 + defectBudget m))
        (grad C (time C (wordArray C W (upper B.B)))) := by
  refine .of_entries fun ⟨i,b⟩ => ?_
  have hb := potential_smooth B b
  have hT : SmoothScalar I (C.T fun q => upper B.B q b) := hb.directional (C.smooth 0)
  have h₁ : Combo (𝓔 (m + 1) (rateArray C B)) 1
      (LapseWords.dW C (i :: W) (C.T fun q => upper B.B q b)) := Combo.of_mem (by
    have h := word_mem (J := I) (e := slabFrame C) (U := rateArray C B) (i :: W) b
    rwa [List.length_cons,hW] at h)
  have h₂ := time_defect_combo (C := C) (B := B) hb (potential_word b) (rate_word b) W hW i
  have hs : SmoothScalar I fun p => C.T (LapseWords.dW C W fun q => upper B.B q b) p -
      LapseWords.dW C W (C.T fun q => upper B.B q b) p :=
    ((dW_smooth C W hb).directional (C.smooth 0)).sub (dW_smooth C W hT)
  have he : (fun p => grad C (time C (wordArray C W (upper B.B))) p (i,b)) =
      LapseWords.dW C (i :: W) (C.T fun q => upper B.B q b) + D I (C.e i.succ) fun p =>
        C.T (LapseWords.dW C W fun q => upper B.B q b) p -
          LapseWords.dW C W (C.T fun q => upper B.B q b) p := funext fun p => by
    have h := action_add (X := C.e i.succ) (dW_smooth C W hT) hs p
    simp only [add_sub_cancel] at h
    exact h
  rw [he]
  exact (h₁.mono subset_union_right le_rfl).add (h₂.mono subset_union_left le_rfl)

end Curvature.Recovery.CapProducts
