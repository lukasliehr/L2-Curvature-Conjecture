import Curvature.Einstein.TameProduct.Allocation
import Curvature.Einstein.TameProduct.Interpolation
import Curvature.Einstein.TameProduct.Factors

/-!
# Products at a fixed spatial order

Lemma 27.29 (`st:fd029-1:tame-product`). A factor can be extracted from
the common field by any linear contraction. In particular Hilbert
direct-sum slots can be selected repeatedly. At order two the sharper
estimate keeps each factor's own H² norm.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Einstein

open Weighted (X MemSobolev unweightedNorm degree euclideanConstant)

variable {ι : Type*} {r : ℕ} {S : Finset ι} {β : ι → Weighted.Index}

def tameConstant (r l : ℕ) : ℝ≥0∞ := (euclideanConstant * 2^r)^l

theorem tameConstant_finite (r l : ℕ) : tameConstant r l < ⊤ :=
  lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top
    (ENNReal.mul_ne_top Weighted.euclideanConstant_finite.ne (ENNReal.pow_ne_top (by norm_num))))

variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

def jetProduct (S : Finset ι) (β : ι → Weighted.Index) (w : ∀ i, X → E i) (x : X) :=
  ∏ i ∈ S, Tame.factor (β i) (w i) x

variable [∀ i, FiniteDimensional ℝ (E i)] {w : ∀ i, X → E i}

theorem mixed_product (hs : S.Nonempty) (hr : 2 ≤ r)
    (hb : ∑ i ∈ S, degree (β i) ≤ r)
    (hw : ∀ i ∈ S, ContDiff ℝ ∞ (w i)) (hm : ∀ i ∈ S, MemSobolev ⊤ r (w i)) :
    ∃ c : ι → ℕ, (∑ i ∈ S, c i ≤ r-2) ∧
      eLpNorm (jetProduct S β w) 2 volume ≤
        euclideanConstant^S.card * ∏ i ∈ S, unweightedNorm ⊤ (2+c i) (w i) := by
  let A := fun i => Tame.factor (β i) (w i)
  let M := fun i j => euclideanConstant * unweightedNorm ⊤ (2+j) (w i)
  have hc : ∀ i ∈ S, Continuous (A i) := fun i hi => Tame.factor_continuous (hw i hi) _
  have h2 (i) (hi : i ∈ S) : eLpNorm (A i) 2 volume ≤ M i (degree (β i)-2) :=
    Tame.factor_two (hw i hi) (β := β i) (by omega)
  have h36 (i) (hi : i ∈ S) (he : degree (β i) = 1) :
      eLpNorm (A i) 3 volume ≤ M i 0 ∧ eLpNorm (A i) 6 volume ≤ M i 0 :=
    Tame.factor_three_six (hw i hi) ((hm i hi).lower_order hr) (β := β i) (by omega)
  have ht (i) (hi : i ∈ S) (hle : degree (β i) ≤ r-2) :
      eLpNorm (A i) ∞ volume ≤ M i (degree (β i)) :=
    Tame.factor_sup (hw i hi) ((hm i hi).lower_order (show 2 + degree (β i) ≤ r by omega)) le_rfl
  obtain ⟨c,hc',h⟩ := Tame.allocate S (fun i => degree (β i)) A M hs hr hb hc h2 h36 ht
  refine ⟨c,hc',h.trans_eq ?_⟩
  unfold M
  rw [Finset.prod_mul_distrib,Finset.prod_const]

theorem tame_product_two (hs : S.Nonempty) (hb : ∑ i ∈ S, degree (β i) ≤ 2)
    (hw : ∀ i ∈ S, ContDiff ℝ ∞ (w i)) (hm : ∀ i ∈ S, MemSobolev ⊤ 2 (w i)) :
    eLpNorm (jetProduct S β w) 2 volume ≤
      tameConstant 2 S.card * ∏ i ∈ S, unweightedNorm ⊤ 2 (w i) := by
  obtain ⟨c,hc,h⟩ := mixed_product hs le_rfl hb hw hm
  have he (i) (hi : i ∈ S) : c i = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hi).trans hc)
  have he' : ∏ i ∈ S, unweightedNorm ⊤ (2+c i) (w i) = ∏ i ∈ S, unweightedNorm ⊤ 2 (w i) :=
    Finset.prod_congr rfl fun i hi => by rw [he i hi,add_zero]
  rw [he'] at h
  refine h.trans (mul_le_mul_left (pow_le_pow_left₀ (zero_le) ?_ _) _)
  exact (mul_one _).symm.le.trans (mul_le_mul_right (by norm_num) _)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {W : X → F}

/-- The slot inclusion is specified by the actual norm-one or
contractive projection for each occurrence. -/
theorem tame_product (hs : S.Nonempty) (hr : 2 ≤ r)
    (hb : ∑ i ∈ S, degree (β i) ≤ r)
    (hW : ContDiff ℝ ∞ W) (hm : MemSobolev ⊤ r W)
    (L : ∀ i, F →L[ℝ] E i) (hL : ∀ i ∈ S, ‖L i‖ ≤ 1) :
    eLpNorm (jetProduct S β (fun i => L i ∘ W)) 2 volume ≤
      tameConstant r S.card * unweightedNorm ⊤ 2 W ^ (S.card-1) * unweightedNorm ⊤ r W := by
  letI := FiniteDimensional.complete ℝ F
  letI (i : ι) := FiniteDimensional.complete ℝ (E i)
  obtain ⟨c,hc,h⟩ := mixed_product (w := fun i => L i ∘ W) hs hr hb
    (fun i _ => (L i).contDiff.comp hW) (fun i _ => hm.linear (L i))
  have hi (i) (h : i ∈ S) : 2+c i ≤ r := by
    have := (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) h).trans hc
    omega
  have hp := Finset.prod_le_prod' (s := S) fun i h =>
    Tame.projected_norm (hm.lower_order (hi i h)) (L i) (hL i h)
  refine h.trans ((mul_le_mul_right (hp.trans (Tame.distribute hs hr hm hc)) _).trans_eq ?_)
  rw [tameConstant,mul_pow]
  simp only [mul_assoc]

/-- For an array of Euclidean arrays, the index map may repeat any
slot. The high- and low-order norms are those of the original array. -/
theorem tame_product_slots {κ : Type*} [Fintype κ] {A : κ → Type*}
    [∀ k, NormedAddCommGroup (A k)] [∀ k, InnerProductSpace ℝ (A k)]
    [∀ k, FiniteDimensional ℝ (A k)] {Y : X → PiLp 2 A}
    (hs : S.Nonempty) (hr : 2 ≤ r) (hb : ∑ i ∈ S, degree (β i) ≤ r)
    (hY : ContDiff ℝ ∞ Y) (hm : MemSobolev ⊤ r Y) (slot : ι → κ) :
    eLpNorm (jetProduct S β (fun i x => Y x (slot i))) 2 volume ≤
      tameConstant r S.card * unweightedNorm ⊤ 2 Y ^ (S.card-1) * unweightedNorm ⊤ r Y :=
  tame_product (E := fun i => A (slot i)) hs hr hb hY hm
    (fun i => PiLp.proj (𝕜 := ℝ) 2 A (slot i)) (fun i _ => Tame.projection_norm A (slot i))

end Curvature.Einstein
