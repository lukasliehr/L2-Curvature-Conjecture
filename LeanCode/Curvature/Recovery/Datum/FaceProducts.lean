import Curvature.Analysis.FiniteHolder
import Curvature.Recovery.Datum.CapProduct
import Curvature.Recovery.Datum.FaceBounds

/-!
# Products on a face for the time commutator

Lemma `st:fd178-1:face-products`. Of the `b ≥ 2` factors of the types `d^h A`, `d^h A₀`, `d^h TB`
and `d^(h+1) B`, the first `e ∈ {1,2}` are estimated in `L⁴(H)` with the budget of the order `h`
and the others in `L^∞(H)` with the budget of the order `h + 1`. The orders of the budgets then add
up to `j`, and the cap product lemma gives the bound `η H_j`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery

open DivCurl (arrayNorm arrayNorm_nonneg)
open LapseWords (dW)
open Optical.FixedFace (Dominated)

namespace ForcingModel

variable {κ : ForcingConstants} {m : ℕ}

/-! ### The factors -/

section Factors

variable (x : ForcingModel.{u₁,u₂,u₃} κ m) (W : List (Fin 3))

/-- The scalar entries of `d^h A`, `d^h A₀`, `d^h TB` and `d^(h+1) B`. These factors have the degree
`h + 1`. -/
def faceFactors (h : ℕ) : Set (x.M → ℝ) :=
  {F | ∃ (W : List (Fin 3)) (i : FactorIndex), W.length = h ∧ F = dW x.C W fun q => x.factors q i}

theorem faceFactors_spatial (l : Fin 3) (α β : Fin 4) :
    dW x.C W (fun q => x.C.A l.succ q α β) ∈ x.faceFactors W.length :=
  ⟨W,.inl (l,α,β),rfl,rfl⟩

theorem faceFactors_temporal (α β : Fin 4) :
    dW x.C W (fun q => x.C.A 0 q α β) ∈ x.faceFactors W.length :=
  ⟨W,.inr (.inl ((),α,β)),rfl,rfl⟩

theorem faceFactors_time (l : Fin 3) (α β : Fin 4) :
    dW x.C W (x.C.T fun q => x.B.B l q α β) ∈ x.faceFactors W.length :=
  ⟨W,.inr (.inr (.inl (l,α,β))),rfl,rfl⟩

theorem faceFactors_potential (i : Fin 3) (l : Fin 3) (α β : Fin 4) :
    dW x.C (W ++ [i]) (fun q => x.B.B l q α β) ∈ x.faceFactors W.length :=
  ⟨W,.inr (.inr (.inr (i,l,α,β))),rfl,dW_append ..⟩

variable {x} {h : ℕ} {F : x.M → ℝ}

theorem faceFactors_smooth (hF : F ∈ x.faceFactors h) : SmoothScalar x.I F := by
  obtain ⟨W,i,-,rfl⟩ := hF
  exact dW_smooth _ _ (x.smooth_factors i)

theorem faceFactors_continuous (hF : F ∈ x.faceFactors h) : Continuous F :=
  (faceFactors_smooth hF).mdifferentiable.continuous

theorem faceFactors_le (hF : F ∈ x.faceFactors h) (p : x.M) :
    |F p| ≤ arrayNorm (jet x.C h x.factors p) := by
  obtain ⟨W,i,rfl,rfl⟩ := hF
  exact word_le_jet x.C W x.factors p i

theorem faceFactors_norm (hF : F ∈ x.faceFactors h) (y : FaceLabel) (p : ℝ≥0∞) :
    eLpNorm F p (x.face y) ≤ x.faceNorm y p (jet x.C h x.factors) :=
  eLpNorm_mono_real (faceFactors_le hF)

end Factors

/-! ### The product -/

section Exponents

variable {b e : ℕ} (hb : e ≤ b)
include hb

theorem count_first : ∑ k : Fin b, (if k.val < e then 1 else 0) = e := by
  have h : {k ∈ Finset.range b | k < e} = Finset.range e := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < e then 1 else 0) b,← Finset.sum_filter,h,
    Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]

theorem first_exponents :
    ∑ k : Fin b, (if k.val < e then (4:ℝ≥0∞) else ⊤)⁻¹ = (4 / (e:ℝ≥0∞))⁻¹ := by
  have h : ∑ k : Fin b, (if k.val < e then (1:ℝ≥0∞) else 0) = e := by
    exact_mod_cast congrArg (Nat.cast (R := ℝ≥0∞)) (count_first hb)
  rw [ENNReal.inv_div (.inr (by norm_num)) (.inr (by norm_num)),div_eq_mul_inv,← h,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem first_orders {h : Fin b → ℕ} {j : ℕ} (hs : ∑ k, (h k + 1) = j + e) :
    ∑ k : Fin b, (if k.val < e then h k else h k + 1) = j := by
  have h' : ∑ k : Fin b, ((if k.val < e then h k else h k + 1) + if k.val < e then 1 else 0) =
      ∑ k, (h k + 1) := Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
  rw [Finset.sum_add_distrib,count_first hb,hs] at h'
  exact Nat.add_right_cancel h'

end Exponents

/-- The bound for fixed degrees. -/
theorem face_product_row {b e j : ℕ} {h : Fin b → ℕ} (hj : j ≤ m) (he : e ≤ 2) (hb : 2 ≤ b)
    (hs : ∑ k, (h k + 1) = j + e) :
    (fun z : ForcingModel.{u₁,u₂,u₃} κ m × FaceLabel => ∏ k : Fin b, z.1.faceNorm z.2
      (if k.val < e then 4 else ⊤) (jet z.1.C (h k) z.1.factors)) ≲
        fun z => ENNReal.ofReal z.1.η * z.1.H' j := by
  have hi := first_orders (he.trans hb) hs
  have hk (k : Fin b) : (if k.val < e then h k else h k + 1) ≤ m :=
    ((Finset.single_le_sum (f := fun k : Fin b => if k.val < e then h k else h k + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans_eq hi).trans hj
  refine (H_product (π := fun z : ForcingModel.{u₁,u₂,u₃} κ m × FaceLabel => z.1)
    (i := fun k => if k.val < e then h k else h k + 1) hj (one_le_two.trans hb) hi.le
      fun k => ?_).le_right fun z => mul_le_mul_left ?_ _
  · have hk' := hk k
    split_ifs at hk' ⊢ with hc
    · exact factors_four hk'
    · exact factors_top hk'
  · exact pow_le_of_le_one zero_le z.1.eta_le_one (by omega)

/-- **Lemma** `st:fd178-1:face-products`. One constant serves all the data, the faces, the numbers
`b ≥ 2` of factors, their degrees `h_k + 1` with the sum `j + e`, and their entries. -/
theorem face_products (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (x : ForcingModel.{u₁,u₂,u₃} κ m) (y : FaceLabel) (j e b : ℕ) (h : Fin b → ℕ)
      (F : Fin b → x.M → ℝ), 1 ≤ j → j ≤ m → e = 1 ∨ e = 2 → 2 ≤ b →
        (∀ k, F k ∈ x.faceFactors (h k)) → ∑ k, (h k + 1) = j + e →
          eLpNorm (fun p => ∏ k, F k p) (4 / (e:ℝ≥0∞)) (x.face y) ≤
            ENNReal.ofReal c * (ENNReal.ofReal x.η * x.H' j) := by
  have key (a : (Σ b : Fin (m + 3), Fin b → Fin (m + 2)) × Fin 3 × Fin (m + 1)) :
      ∃ c : ℝ, 2 ≤ a.1.1.val → ∑ k, ((a.1.2 k).val + 1) = a.2.2.val + a.2.1.val →
        ∀ z : ForcingModel.{u₁,u₂,u₃} κ m × FaceLabel, ∏ k, z.1.faceNorm z.2
          (if k.val < a.2.1.val then 4 else ⊤) (jet z.1.C (a.1.2 k).val z.1.factors) ≤
            ENNReal.ofReal c * (ENNReal.ofReal z.1.η * z.1.H' a.2.2.val) := by
    by_cases hb : 2 ≤ a.1.1.val
    · by_cases hs : ∑ k, ((a.1.2 k).val + 1) = a.2.2.val + a.2.1.val
      · obtain ⟨c,-,hc⟩ := (face_product_row.{u₁,u₂,u₃} (κ := κ) (h := fun k => (a.1.2 k).val)
          (Nat.lt_succ_iff.mp a.2.2.isLt) (Nat.lt_succ_iff.mp a.2.1.isLt) hb hs).bound
        exact ⟨c,fun _ _ => hc⟩
      · exact ⟨0,fun _ h => absurd h hs⟩
    · exact ⟨0,fun h => absurd h hb⟩
  choose c hc using key
  obtain ⟨c₀,hc₀⟩ := Finite.exists_le c
  refine ⟨max 1 c₀,le_max_left _ _,fun x y j e b h F _ hj he hb hF hs => ?_⟩
  have he' : e ≤ 2 := by omega
  have hh (k : Fin b) : h k + 1 ≤ j + e := (Finset.single_le_sum (f := fun k => h k + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans_eq hs
  have hb' : b ≤ j + e := by
    refine le_trans ?_ hs.le
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun k => h k + 1) 1 fun k _ => by omega
  haveI : Nonempty (Fin b) := ⟨⟨0,by omega⟩⟩
  refine (eLpNorm_finset_prod_le Finset.univ_nonempty (first_exponents (he'.trans hb))
    fun k _ => (faceFactors_continuous (hF k)).aestronglyMeasurable).trans ?_
  refine (Finset.prod_le_prod' fun k _ => faceFactors_norm (hF k) y _).trans ?_
  have := hc ⟨⟨⟨b,by omega⟩,fun k => ⟨h k,by have := hh k; omega⟩⟩,⟨e,by omega⟩,⟨j,by omega⟩⟩ hb hs
    (x,y)
  exact this.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((hc₀ _).trans (le_max_right _ _))) _)

end ForcingModel

end Curvature.Recovery
