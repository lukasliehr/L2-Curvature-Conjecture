import Curvature.Algebra.Components
import Curvature.ProductSlab.Atoms.NullForm
import Curvature.ProductSlab.Atoms.NullForm.Frame

/-!
# The curl of a spatial array and the null forms of the connection

For Corollary `st:improve2B:fixed:connection`. The curl of a spatial array B of independent internal
entries is `c_i = ∑ ε_{ijk} e_jB_k`. Its divergence contains only commutators of the frame, which
are of the form `A dB`. For `A = c + E` the null forms of A differ from those of c by products with
`dE`, and the contracted products of A differ from the null forms by a product with the divergence.
All statements are pointwise on the closed slab.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Wave (Point)
open Wave.Normal
open WeylArray (epsilon)

/-- The alternating curl `c_i = ∑ ε_{ijk} e_jB_k`, entrywise in the internal slot, `ε₁₂₃ = 1`. -/
def Product.curl {S : ℝ} (P : Product S) (B : Point 3 → Entries) (p : Point 3) : Entries :=
  WithLp.toLp 2 fun a => ∑ j, ∑ k, epsilon a.1 j k * P.d j (fun q => B q (k,a.2)) p

theorem alternating_abs (i j k : Fin 3) : |epsilon i j k| ≤ 1 := by
  unfold epsilon
  split_ifs <;> norm_num

/-- The length of an array is at most the sum of its entries. -/
theorem entries_norm_le (x : Entries) : ‖x‖ ≤ ∑ a, |x a| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  simpa only [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    fun a (_ : a ∈ Finset.univ) => abs_nonneg (x a)

section Null

variable {M ι κ : Type*} [Fintype ι] [Fintype κ] (i j : Fin 3) (p : M)

/-- The null form of two finite sums. -/
theorem nullForm_sum (c : ι → ℝ) (c' : κ → ℝ) (x : ι → Fin 3 → M → ℝ) (y : κ → Fin 3 → M → ℝ) :
    nullForm (fun m p => ∑ a, c a * x a m p) (fun m p => ∑ b, c' b * y b m p) i j p =
      ∑ a, ∑ b, c a * c' b * nullForm (x a) (y b) i j p := by
  simp only [nullForm,Finset.sum_mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem nullForm_abs {x y : Fin 3 → M → ℝ} {a b : ℝ} (hx : ∀ m, |x m p| ≤ a)
    (hy : ∀ m, |y m p| ≤ b) : |nullForm x y i j p| ≤ 2 * (a * b) := by
  have h (k l : Fin 3) : |x k p * y l p| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul (hx k) (hy l) (abs_nonneg _) ((abs_nonneg _).trans (hx k))
  rw [nullForm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h i j) (h j i))

end Null

namespace Product

variable {S : ℝ} {P : Product S} {B : Point 3 → Entries} (hB : ContDiffOn ℝ ∞ B (strip 0 S))
    (a : Fin 3 × Slot)

include hB

theorem entry_smooth : ContDiffOn ℝ ∞ (fun q => B q a) (strip 0 S) :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp_contDiffOn hB

theorem curl_smooth : ContDiffOn ℝ ∞ (P.curl B) (strip 0 S) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 × Slot => ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun a => ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
      contDiffOn_const.mul (P.d_smooth (entry_smooth hB (k,a.2)) j))

variable {p : Point 3} (hp : p ∈ strip 0 S)

include hp

theorem d_entry (i : Fin 3) : P.d i (fun q => B q a) p = P.d i B p a :=
  P.d_clm hB hp i (EuclideanSpace.proj (𝕜 := ℝ) a)

theorem d_entry_le (i : Fin 3) : |P.d i (fun q => B q a) p| ≤ ‖P.grad B p‖ := by
  rw [d_entry hB a hp]
  exact (PiLp.norm_apply_le (P.d i B p) a).trans (PiLp.norm_apply_le (P.grad B p) i)

theorem second_entry_le (i j : Fin 3) :
    |P.d i (P.d j fun q => B q a) p| ≤ ‖P.grad₂ B p‖ := by
  rw [P.d_congr (w := fun q => P.d j B q a) (fun q hq => d_entry hB a hq j) hp,
    d_entry (P.d_smooth hB j) a hp]
  exact (PiLp.norm_apply_le (P.d i (P.d j B) p) a).trans (PiLp.norm_apply_le (P.grad₂ B p) (i,j))

/-- The gradient of an entry is bounded by the gradient of the array. -/
theorem grad_entry_le : ‖P.grad (fun q => B q a) p‖ ≤ ‖P.grad B p‖ := by
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [grad_apply,grad_apply,d_entry hB a hp]
  exact PiLp.norm_apply_le (P.d i B p) a

/-- The gradient of an array is at most the sum of the gradients of the entries. -/
theorem grad_le_sum : ‖P.grad B p‖ ≤ ∑ a, ‖P.grad (fun q => B q a) p‖ := by
  classical
  have h (x : PiLp 2 fun _ : Fin 3 => Entries) :
      ‖x‖ = ‖WithLp.toLp 2 fun a : Fin 3 × Slot => (WithLp.toLp 2 fun i => x i a :
        EuclideanSpace ℝ (Fin 3))‖ := by
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_comm]
  have h' (y : PiLp 2 fun _ : Fin 3 × Slot => EuclideanSpace ℝ (Fin 3)) : ‖y‖ ≤ ∑ a, ‖y a‖ := by
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,?_⟩
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun a (_ : a ∈ Finset.univ) => norm_nonneg (y a)
  rw [h]
  refine (h' _).trans_eq (Finset.sum_congr rfl fun a _ => congrArg norm ?_)
  refine PiLp.ext fun i => ?_
  exact (d_entry hB a hp i).symm

theorem d_curl (i : Fin 3) : P.d i (fun q => P.curl B q a) p =
    ∑ j, ∑ k, epsilon a.1 j k * P.d i (P.d j fun q => B q (k,a.2)) p := by
  change P.d i (fun q => ∑ j, ∑ k, epsilon a.1 j k * P.d j (fun q => B q (k,a.2)) q) p = _
  have h (j k : Fin 3) := P.d_smooth (entry_smooth hB (k,a.2)) j
  rw [P.d_sum _ (fun j _ => ContDiffOn.sum fun k _ => contDiffOn_const.mul (h j k)) hp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [P.d_sum _ (fun k _ => contDiffOn_const.mul (h j k)) hp]
  exact Finset.sum_congr rfl fun k _ =>
    P.d_clm (h j k) hp i (epsilon a.1 j k • ContinuousLinearMap.id ℝ ℝ)

theorem d_curl_le (i : Fin 3) : |P.d i (fun q => P.curl B q a) p| ≤ 9 * ‖P.grad₂ B p‖ := by
  rw [d_curl hB a hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
      (show _ ≤ ‖P.grad₂ B p‖ from ?_))).trans_eq ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (alternating_abs _ _ _)).trans
      (second_entry_le hB (k,a.2) hp i j)
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring

/-- The curl is bounded by the gradient. -/
theorem curl_le : ‖P.curl B p‖ ≤ 162 * ‖P.grad B p‖ := by
  refine (entries_norm_le _).trans ((Finset.sum_le_sum fun a _ =>
    (show _ ≤ 9 * ‖P.grad B p‖ from ?_)).trans_eq ?_)
  · change |∑ j, ∑ k, epsilon a.1 j k * P.d j (fun q => B q (k,a.2)) p| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
        (show _ ≤ ‖P.grad B p‖ from ?_))).trans_eq ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (alternating_abs _ _ _)).trans
        (d_entry_le hB (k,a.2) hp j)
    · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring
  · have hc : Fintype.card (Fin 3 × Slot) = 18 := by decide
    rw [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul]
    ring

end Product

/-! ### The commutator and the divergence of the curl -/

section Divergence

variable {S : ℝ} {P : Product S} {A : Point 3 → Entries} (hA : P.Connection A) {p : Point 3}
    (hp : p ∈ strip 0 S)

include hp in
/-- The derivatives of a real scalar and of its complexification. -/
theorem Product.d_complex {b : Point 3 → ℝ} (hb : ContDiffOn ℝ ∞ b (strip 0 S)) (i j : Fin 3) :
    P.d i (fun q => (b q : ℂ)) p = ((P.d i b p : ℝ) : ℂ) ∧
      P.d i (P.d j fun q => (b q : ℂ)) p = ((P.d i (P.d j b) p : ℝ) : ℂ) :=
  ⟨P.d_clm hb hp i Complex.ofRealCLM,
    (P.d_congr (w := fun q => ((P.d j b q : ℝ) : ℂ))
      (fun _ hq => P.d_clm hb hq j Complex.ofRealCLM) hp i).trans
        (P.d_clm (P.d_smooth hb j) hp i Complex.ofRealCLM)⟩

include hp in
theorem Product.grad_complex {b : Point 3 → ℝ} (hb : ContDiffOn ℝ ∞ b (strip 0 S)) :
    ‖P.grad (fun q => (b q : ℂ)) p‖ = ‖P.grad b p‖ := by
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [P.grad_apply,P.grad_apply,(d_complex hp hb i i).1,Complex.norm_real]

include hA hp

/-- The commutator of two frame derivatives of a real scalar is bounded by `|A||db|`. -/
theorem Product.Connection.commutator_real {b : Point 3 → ℝ} (hb : ContDiffOn ℝ ∞ b (strip 0 S))
    (i j : Fin 3) :
    |P.d i (P.d j b) p - P.d j (P.d i b) p| ≤ 4 * (‖A p‖ * ‖P.grad b p‖) := by
  have hc : ContDiffOn ℝ ∞ (fun q => (b q : ℂ)) (strip 0 S) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hb
  have h := P.commutator_eq hp hc i j
  rw [(Product.d_complex hp hb i j).2,(Product.d_complex hp hb j i).2,← sub_eq_iff_eq_add',
    ← Complex.ofReal_sub] at h
  rw [← Real.norm_eq_abs,← Complex.norm_real,h,← mul_assoc,← Product.grad_complex hp hb]
  exact hA.commutator_le hp i j _

/-- The divergence of the curl contains only commutators. -/
theorem Product.Connection.div_curl {B : Point 3 → Entries} (hB : ContDiffOn ℝ ∞ B (strip 0 S))
    (s : Slot) : |∑ l, P.d l (fun q => P.curl B q (l,s)) p| ≤ 12 * (‖A p‖ * ‖P.grad B p‖) := by
  have h (k : Fin 3) := fun i j => (hA.commutator_real hp (Product.entry_smooth hB (k,s)) i j).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Product.grad_entry_le hB (k,s) hp)
      (norm_nonneg _)) zero_le_four)
  have he : ∑ l, P.d l (fun q => P.curl B q (l,s)) p =
      (P.d 0 (P.d 1 fun q => B q (2,s)) p - P.d 1 (P.d 0 fun q => B q (2,s)) p) +
      (P.d 1 (P.d 2 fun q => B q (0,s)) p - P.d 2 (P.d 1 fun q => B q (0,s)) p) +
      (P.d 2 (P.d 0 fun q => B q (1,s)) p - P.d 0 (P.d 2 fun q => B q (1,s)) p) := by
    simp only [Product.d_curl hB _ hp]
    simp +decide [Fin.sum_univ_three,epsilon,barL,barR]
    ring
  rw [he]
  refine (abs_add_three _ _ _).trans ((add_le_add_three (h 2 0 1) (h 0 1 2) (h 1 2 0)).trans_eq ?_)
  ring

end Divergence

end Curvature.ProductSlab.FixedPhase
