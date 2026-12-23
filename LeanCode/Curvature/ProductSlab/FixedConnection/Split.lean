import Curvature.ProductSlab.FixedConnection.Leaf

/-!
# Splitting of the quadratic arrays of the connection

For Corollary `st:improve2B:fixed:connection`. Let `A = c + E` with the curl c of B. Every entry of
the arrays `Q_ij(a,a')` and `∑ₗ (e_ma_l)(e_la'_k)` is a sum of null forms of the second derivatives
of B with coefficients of absolute value at most one, and an error which is bounded by
`(|dE| + |A||dB|)(|dA| + |d²B|)`. For the contracted products one product is added and subtracted
for each l, and the divergence of the curl contains only commutators.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Recovery.ArrayDual
open Wave (Point)
open Wave.Normal
open WeylArray (epsilon)

namespace Product

variable {S : ℝ} (P : Product S) (A B : Point 3 → Entries)

/-- The null form `Q_ij(e_kB_a,e_lB_b)` of two derivatives of entries of the potential. -/
def curlForm (u w : Fin 3 × Fin 3 × Slot) (i j : Fin 3) : Point 3 → ℝ :=
  nullForm (fun m => P.d m (P.d u.1 fun q => B q u.2)) (fun m => P.d m (P.d w.1 fun q => B q w.2))
    i j

/-- The null form `Q_ij(c_b,c_{b'})` of two entries of the curl as a sum of null forms. -/
def mainForm (b b' : Fin 3 × Slot) (i j : Fin 3) (p : Point 3) : ℝ :=
  ∑ u : Fin 3 × Fin 3, ∑ w : Fin 3 × Fin 3, epsilon b.1 u.1 u.2 * epsilon b'.1 w.1 w.2 *
    P.curlForm B (u.1,u.2,b.2) (w.1,w.2,b'.2) i j p

/-- The weight `|dE| + |A||dB|` with `E = A - c`. -/
def firstWeight (p : Point 3) : ℝ :=
  ‖P.grad (fun q => A q - P.curl B q) p‖ + ‖A p‖ * ‖P.grad B p‖

/-- The weight `|dA| + |d²B|`. -/
def secondWeight (p : Point 3) : ℝ := ‖P.grad A p‖ + ‖P.grad₂ B p‖

variable {P A B} (hA : P.Connection A) (hB : ContDiffOn ℝ ∞ B (strip 0 S)) (b b' : Fin 3 × Slot)
    (i j : Fin 3)

theorem weights_nonneg (p : Point 3) :
    0 ≤ ‖P.grad (fun q => A q - P.curl B q) p‖ ∧ 0 ≤ ‖A p‖ * ‖P.grad B p‖ ∧
      0 ≤ ‖P.grad A p‖ ∧ 0 ≤ ‖P.grad₂ B p‖ :=
  ⟨norm_nonneg _,mul_nonneg (norm_nonneg _) (norm_nonneg _),norm_nonneg _,norm_nonneg _⟩

include hB in
theorem curlForm_continuous (u w : Fin 3 × Fin 3 × Slot) :
    ContinuousOn (P.curlForm B u w i j) (strip 0 S) := by
  have h (u : Fin 3 × Fin 3 × Slot) (m : Fin 3) :=
    (P.d_smooth (P.d_smooth (entry_smooth hB u.2) u.1) m).continuousOn
  exact ((h u i).mul (h w j)).sub ((h u j).mul (h w i))

include hB in
theorem mainForm_continuous : ContinuousOn (P.mainForm B b b' i j) (strip 0 S) :=
  continuousOn_finsetSum _ fun _ _ => continuousOn_finsetSum _ fun _ _ =>
    continuousOn_const.mul (curlForm_continuous hB i j _ _)

/-- The two quadratic arrays of A are continuous on the closed slab. -/
theorem quadratic_continuous (hA : ContDiffOn ℝ ∞ A (strip 0 S)) :
    (∀ a, ContinuousOn (P.nullArray A a) (strip 0 S)) ∧
      ∀ a, ContinuousOn (P.crossArray A a) (strip 0 S) := by
  have hd (b : Fin 3 × Slot) (m : Fin 3) : ContinuousOn (P.d m fun q => A q b) (strip 0 S) :=
    (P.d_smooth (entry_smooth hA b) m).continuousOn
  constructor
  · intro a
    have h₁ := (hd a.2.1 a.1.1).mul (hd a.2.2 a.1.2)
    have h₂ := (hd a.2.1 a.1.2).mul (hd a.2.2 a.1.1)
    exact h₁.sub h₂
  · intro a
    have h (l : Fin 3) := (hd (l,a.2.1) a.1.1).mul (hd (a.1.2,a.2.2) l)
    exact continuousOn_finsetSum _ fun l _ => h l

include hA hB in
theorem weights_continuous : ContinuousOn (P.firstWeight A B) (strip 0 S) ∧
    ContinuousOn (P.secondWeight A B) (strip 0 S) :=
  ⟨(P.grad_smooth (hA.smooth.sub (curl_smooth hB))).continuousOn.norm.add
      (hA.smooth.continuousOn.norm.mul (P.grad_smooth hB).continuousOn.norm),
    (P.grad_smooth hA.smooth).continuousOn.norm.add (P.grad₂_smooth hB).continuousOn.norm⟩

variable {p : Point 3} (hp : p ∈ strip 0 S)

include hp

include hB in
theorem null_curl : nullForm (fun m => P.d m fun q => P.curl B q b)
    (fun m => P.d m fun q => P.curl B q b') i j p = P.mainForm B b b' i j p := by
  have h (b : Fin 3 × Slot) (m : Fin 3) : P.d m (fun q => P.curl B q b) p =
      ∑ u : Fin 3 × Fin 3, epsilon b.1 u.1 u.2 * P.d m (P.d u.1 fun q => B q (u.2,b.2)) p :=
    (d_curl hB b hp m).trans (Fintype.sum_prod_type' _).symm
  rw [nullForm,h b i,h b' j,h b j,h b' i]
  exact nullForm_sum i j p (fun u : Fin 3 × Fin 3 => epsilon b.1 u.1 u.2)
    (fun w : Fin 3 × Fin 3 => epsilon b'.1 w.1 w.2)
    (fun u m => P.d m (P.d u.1 fun q => B q (u.2,b.2)))
    fun w m => P.d m (P.d w.1 fun q => B q (w.2,b'.2))

include hA hB

/-- The derivatives of the entries split as `dA = dE + dc`. -/
theorem d_split (m : Fin 3) : P.d m (fun q => A q b) p =
    P.d m (fun q => A q b - P.curl B q b) p + P.d m (fun q => P.curl B q b) p := by
  have hs := hA.smooth.sub (curl_smooth (P := P) hB)
  refine Eq.trans ?_ (P.d_add (entry_smooth hs b) (entry_smooth (curl_smooth hB) b) hp m)
  exact P.d_congr (fun q _ => (sub_add_cancel (A q b) (P.curl B q b)).symm) hp m

theorem d_rest_le (m : Fin 3) : |P.d m (fun q => A q b - P.curl B q b) p| ≤
    ‖P.grad (fun q => A q - P.curl B q) p‖ :=
  d_entry_le (hA.smooth.sub (curl_smooth (P := P) hB)) b hp m

/-- The null forms of the entries of A are those of the curl up to products with `dE`. -/
theorem null_error : |nullForm (fun m => P.d m fun q => A q b) (fun m => P.d m fun q => A q b')
    i j p - P.mainForm B b b' i j p| ≤ 18 * (P.firstWeight A B p * P.secondWeight A B p) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := weights_nonneg (P := P) (A := A) (B := B) p
  have e₁ := nullForm_abs i j p (x := fun m => P.d m fun q => A q b - P.curl B q b)
    (y := fun m => P.d m fun q => A q b') (d_rest_le hA hB b hp)
      fun m => d_entry_le hA.smooth b' hp m
  have e₂ := nullForm_abs i j p (x := fun m => P.d m fun q => P.curl B q b)
    (y := fun m => P.d m fun q => A q b' - P.curl B q b') (d_curl_le hB b hp)
      (d_rest_le hA hB b' hp)
  have he : nullForm (fun m => P.d m fun q => A q b) (fun m => P.d m fun q => A q b') i j p -
      P.mainForm B b b' i j p = nullForm (fun m => P.d m fun q => A q b - P.curl B q b)
        (fun m => P.d m fun q => A q b') i j p +
      nullForm (fun m => P.d m fun q => P.curl B q b)
        (fun m => P.d m fun q => A q b' - P.curl B q b') i j p := by
    rw [← null_curl hB b b' i j hp]
    simp only [nullForm]
    rw [d_split hA hB b hp i,d_split hA hB b hp j,d_split hA hB b' hp i,d_split hA hB b' hp j]
    ring
  rw [he,firstWeight,secondWeight]
  refine (abs_add_le _ _).trans ((add_le_add e₁ e₂).trans ?_)
  nlinarith [mul_nonneg h₁ h₃,mul_nonneg h₁ h₄,mul_nonneg h₂ h₃,mul_nonneg h₂ h₄]

/-- The divergence of A in the spatial index is bounded by the first weight. -/
theorem divergence_le (s : Slot) :
    |∑ l, P.d l (fun q => A q (l,s)) p| ≤ 12 * P.firstWeight A B p := by
  obtain ⟨h₁,h₂,-,-⟩ := weights_nonneg (P := P) (A := A) (B := B) p
  have h : ∑ l, P.d l (fun q => A q (l,s)) p =
      ∑ l, P.d l (fun q => A q (l,s) - P.curl B q (l,s)) p +
        ∑ l, P.d l (fun q => P.curl B q (l,s)) p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => d_split hA hB (l,s) hp l
  have h₃ : |∑ l, P.d l (fun q => A q (l,s) - P.curl B q (l,s)) p| ≤
      3 * ‖P.grad (fun q => A q - P.curl B q) p‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ =>
      d_rest_le hA hB (l,s) hp l).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [h,firstWeight]
  refine (abs_add_le _ _).trans ((add_le_add h₃ (hA.div_curl hp hB s)).trans ?_)
  linarith

/-- The contracted products are null forms of the curl up to the same error. -/
theorem cross_error (a : (Fin 3 × Fin 3) × Slot × Slot) :
    |P.crossArray A a p - ∑ l, P.mainForm B (l,a.2.1) (a.1.2,a.2.2) a.1.1 l p| ≤
      66 * (P.firstWeight A B p * P.secondWeight A B p) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := weights_nonneg (P := P) (A := A) (B := B) p
  have hs : P.crossArray A a p - ∑ l, P.mainForm B (l,a.2.1) (a.1.2,a.2.2) a.1.1 l p =
      ∑ l, (nullForm (fun m => P.d m fun q => A q (l,a.2.1))
        (fun m => P.d m fun q => A q (a.1.2,a.2.2)) a.1.1 l p -
          P.mainForm B (l,a.2.1) (a.1.2,a.2.2) a.1.1 l p) +
      (∑ l, P.d l (fun q => A q (l,a.2.1)) p) *
        P.d a.1.1 (fun q => A q (a.1.2,a.2.2)) p := by
    rw [crossArray,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [nullForm]
    ring
  have h₅ : |∑ l, (nullForm (fun m => P.d m fun q => A q (l,a.2.1))
      (fun m => P.d m fun q => A q (a.1.2,a.2.2)) a.1.1 l p -
        P.mainForm B (l,a.2.1) (a.1.2,a.2.2) a.1.1 l p)| ≤
      54 * (P.firstWeight A B p * P.secondWeight A B p) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ =>
      null_error hA hB (l,a.2.1) (a.1.2,a.2.2) a.1.1 l hp).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have hw : 0 ≤ P.firstWeight A B p := add_nonneg h₁ h₂
  have h₆ : |(∑ l, P.d l (fun q => A q (l,a.2.1)) p) *
      P.d a.1.1 (fun q => A q (a.1.2,a.2.2)) p| ≤
        12 * (P.firstWeight A B p * P.secondWeight A B p) := by
    rw [abs_mul,← mul_assoc]
    exact mul_le_mul (divergence_le hA hB hp a.2.1)
      ((d_entry_le hA.smooth (a.1.2,a.2.2) hp a.1.1).trans (le_add_of_nonneg_right h₄))
        (abs_nonneg _) (mul_nonneg (by norm_num) hw)
  rw [hs]
  refine (abs_add_le _ _).trans ((add_le_add h₅ h₆).trans_eq ?_)
  ring

end Product

end Curvature.ProductSlab.FixedPhase
