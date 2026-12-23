import Curvature.Recovery.CapProducts.Families
import Curvature.Recovery.TimeWord.Conversion

/-!
# Products with a lower bound on the number of factors

For Lemma `st:fd177-1:curvature` and Proposition `st:a25-cap-data:restart`. The class `long m r w`
collects the products of weight `w` with at least `m` factors, at most `r` of which come from the
second array. It is multiplicative, and an ordered word of length `p` maps it into `long m r (w+p)`
with a budget depending only on `w` and `p`. The formal products of the conversion of intrinsic
into ordered derivatives have one factor more than the number of their rotations. Hence every
correction term has at least two factors, and its weight is the order of the derivative plus the
weight of the tensor components.
-/

open Module Set
open scoped ContDiff Manifold Pointwise Topology
noncomputable section

namespace Curvature.Recovery.CapWords

open CapProducts
open Connection.Words (Entry composite composite_append composite_smooth)
open Conversion (Product correction)

section Frame

variable {E K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N] (J : ModelWithCorners ℝ E K)
  (e : Fin 3 → ∀ p : N, TangentSpace J p) {κ κ' : Type*}

/-- The products of weight `w` with at least `m` factors, at most `r` of which come from `P`. -/
def long (Φ : N → κ → ℝ) (P : N → κ' → ℝ) (m r w : ℕ) : Set (N → ℝ) :=
  {F | ∃ l, m ≤ l ∧ F ∈ products J e Φ P l r w}

variable {J e} {Φ : N → κ → ℝ} {P : N → κ' → ℝ} {m m' r r' w w' p : ℕ} {F G : N → ℝ} {k k' : ℝ}

theorem long_mono (hm : m' ≤ m) (hr : r ≤ r') : long J e Φ P m r w ⊆ long J e Φ P m' r' w := by
  rintro F ⟨l,hl,h⟩
  exact ⟨l,hm.trans hl,products_mono h hr⟩

theorem long_mul_subset : long J e Φ P m r w * long J e Φ P m' r' w' ⊆
    long J e Φ P (m + m') (r + r') (w + w') := by
  rintro _ ⟨F,⟨l,hl,hF⟩,G,⟨l',hl',hG⟩,rfl⟩
  exact ⟨l + l',Nat.add_le_add hl hl',products_mul hF hG⟩

/-- The empty product. -/
theorem one_mem_long : (fun _ => 1) ∈ long J e Φ P 0 0 0 :=
  ⟨0,le_rfl,fun _ => ⟨false,0⟩,fun _ _ => 1,fun a => a.elim0,by simp,by simp,by simp⟩

theorem first_subset : entries J e p Φ ⊆ long J e Φ P 1 0 (p + 1) := fun _ h =>
  ⟨1,le_rfl,products_first h⟩

theorem second_subset : entries J e p P ⊆ long J e Φ P 1 1 (p + 2) := fun _ h =>
  ⟨1,le_rfl,products_second h⟩

/-- The class grows with the two families of entries. -/
theorem long_arrays {ι ι' : Type*} {Φ' : N → ι → ℝ} {P' : N → ι' → ℝ}
    (hΦ : ∀ p, entries J e p Φ ⊆ entries J e p Φ') (hP : ∀ p, entries J e p P ⊆ entries J e p P') :
    long J e Φ P m r w ⊆ long J e Φ' P' m r w := by
  rintro F ⟨l,hl,y,u,hu,hw,hs,hF⟩
  refine ⟨l,hl,y,u,fun a => ?_,hw,hs,hF⟩
  have h := hu a
  rw [Factor.family] at h ⊢
  split_ifs at h ⊢
  · exact hP _ h
  · exact hΦ _ h

theorem combo_mul (h : Combo (long J e Φ P m r w) k F) (h' : Combo (long J e Φ P m' r' w') k' G) :
    Combo (long J e Φ P (m + m') (r + r') (w + w')) (k * k') fun x => F x * G x :=
  (h.mul h').mono long_mul_subset le_rfl

/-! ### Words -/

section Words

variable [IsManifold J ∞ N] (he : ∀ i, SmoothField J (e i))
  (hΦ : ∀ b, SmoothScalar J fun x => Φ x b)
include he hΦ

/-- A word on a combination of entries of order zero. -/
theorem entry_word (h : Combo (entries J e 0 Φ) k F) (W : List (Fin 3)) :
    Combo (entries J e W.length Φ) k (composite J e W F) := by
  have h' := h.word he (entries_smooth he hΦ) W zero_le_one fun u hu =>
    Combo.of_mem (entries_word hu W)
  rwa [mul_one,zero_add] at h'

variable (hP : ∀ b, SmoothScalar J fun x => P x b)
include hP

theorem long_smooth : ∀ F ∈ long J e Φ P m r w, SmoothScalar J F := by
  rintro F ⟨l,-,hF⟩
  exact products_smooth he hΦ hP F hF

/-- A word on a combination of products. The number of factors is at most the weight. -/
theorem combo_word (h : Combo (long J e Φ P m r w) k F) (W : List (Fin 3)) :
    Combo (long J e Φ P m r (w + W.length)) (k * w ^ W.length) (composite J e W F) := by
  refine h.word he (long_smooth he hΦ hP) W (by positivity) ?_
  rintro u ⟨l,hl,hu⟩
  exact (products_word he hΦ hP hu W).mono (fun G hG => ⟨l,hl,hG⟩)
    (pow_le_pow_left₀ (Nat.cast_nonneg l) (Nat.cast_le.mpr (products_length hu)) _)

end Words

/-! ### Formal products of the conversion -/

section Formal

variable [IsManifold J ∞ N] (he : ∀ i, SmoothField J (e i))
  (hΦ : ∀ b, SmoothScalar J fun x => Φ x b) {ρ : Entry → N → ℝ}
  (hρ : ∀ a, Combo (entries J e 0 Φ) 1 (ρ a))
include he hΦ hρ

/-- The product of the rotation factors `∏ d^{p_α} r` has the weight `∑ (p_α + 1)`. -/
theorem rotations_combo (R : List (List (Fin 3) × Entry)) :
    Combo (long J e Φ P R.length 0 (R.map fun q => q.1.length + 1).sum) 1
      fun x => (R.map fun q => composite J e q.1 (ρ q.2) x).prod := by
  induction R with
  | nil => exact Combo.of_mem one_mem_long
  | cons q R ih =>
    have h := combo_mul (((entry_word he hΦ (hρ q.2) q.1).mono first_subset le_rfl)) ih
    rw [mul_one,zero_add,add_comm 1] at h
    have hf : (fun x => ((q :: R).map fun q => composite J e q.1 (ρ q.2) x).prod) = fun x =>
        composite J e q.1 (ρ q.2) x * (R.map fun q => composite J e q.1 (ρ q.2) x).prod :=
      funext fun x => by rw [List.map_cons,List.prod_cons]
    rw [hf,List.map_cons,List.sum_cons]
    exact h

/-- The value `(∏ d^{p_α} r) d^h u` of a formal product. -/
theorem eval_combo {b c : ℕ} {u : (Fin b → Fin 3) → N → ℝ} (t : Product b)
    (hu : Combo (long J e Φ P 1 r (c + t.word.length)) k (composite J e t.word (u t.slots))) :
    Combo (long J e Φ P (t.rotations.length + 1) r (c + t.order)) k (t.eval J e ρ u) := by
  have h := combo_mul (rotations_combo (P := P) he hΦ hρ t.rotations) hu
  rw [one_mul,zero_add] at h
  have hw : (t.rotations.map fun q => q.1.length + 1).sum + (c + t.word.length) = c + t.order := by
    rw [Product.order]
    omega
  rw [hw] at h
  exact h

end Formal

end Frame

/-! ### Coefficients of the conversion -/

/-- The sum of the absolute coefficients in the expansion of all components of `∇^n W` for a tensor
`W` of rank `b`. -/
def correctionBudget (b n : ℕ) : ℝ :=
  ∑ K : Fin (b+n) → Fin 3, ∑ t ∈ (correction n K).support, |correction n K t|

theorem correctionBudget_nonneg (b n : ℕ) : 0 ≤ correctionBudget b n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem correction_le_budget {b n : ℕ} (K : Fin (b+n) → Fin 3) :
    ∑ t ∈ (correction n K).support, |correction n K t| ≤ correctionBudget b n :=
  Finset.single_le_sum (f := fun K : Fin (b+n) → Fin 3 =>
    ∑ t ∈ (correction n K).support, |correction n K t|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ K)

/-- A finitely supported sum of combinations. -/
theorem finsupp_combo {α N : Type*} (c : α →₀ ℝ) {S : Set (N → ℝ)} {k : ℝ}
    {f : α → N → ℝ} (h : ∀ t ∈ c.support, Combo S k (f t)) :
    Combo S ((∑ t ∈ c.support, |c t|) * k) fun x => c.sum fun t a => a * f t x := by
  have hs := Combo.sum (S := S) (K := (∑ t ∈ c.support, |c t|) * k)
    (fun t : c.support => (h t t.property).smul (c t)) (by
      rw [← Finset.sum_mul]
      exact (congrArg (· * k) (Finset.sum_coe_sort c.support fun t => |c t|)).le)
  have he : (∑ t : c.support, c t • f t) = fun x => c.sum fun t a => a * f t x := funext fun x => by
    rw [Finset.sum_apply]
    exact Finset.sum_coe_sort c.support fun t => c t * f t x
  rwa [he] at hs

end Curvature.Recovery.CapWords
