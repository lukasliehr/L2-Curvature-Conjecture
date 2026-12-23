import Curvature.Connection.Words.Commutator
import Curvature.Recovery.Order.JetProducts
import Curvature.Recovery.Order.LeafArrays

/-!
# The Laplacian of a spatial jet

For `st:fd175-1:remainder-elliptic`. The commutator of an ordered word with the scalar Laplacian of
a leaf bounds `Δd^jU - d^jΔU` by the products `d^rA d^s(dU)` with `r+s = j` and `d^rA d^sA d^tU`
with `r+s+t = j`. The constant depends only on `j` and the number of entries.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

universe u₁ u₂ u₃ u₄ u₅

namespace Curvature.Recovery

open Connection (D Level Setting operatorComm)
open Connection.Words (Term composite composite_restrict leafValue leaf_word_commutator)
open DivCurl (arrayNorm arrayNorm_nonneg)
open LapseWords (dW)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {κ κ' κ'' : Type*} [Fintype κ] [Fintype κ'] [Fintype κ'']

/-- The jets of the gradient are the jets of one order more, for every normed model space. -/
theorem jet_gradient (U : M → κ → ℝ) (r : ℕ) (p : M) :
    arrayNorm (jet C r (grad C U) p) = arrayNorm (jet C (r + 1) U p) := by
  let e : (Fin r → Fin 3) × (Fin 1 → Fin 3) × κ ≃ (Fin r → Fin 3) × Fin 3 × κ :=
    (Equiv.refl _).prodCongr ((Equiv.funUnique (Fin 1) (Fin 3)).prodCongr (Equiv.refl κ))
  rw [jet_add,← DivCurl.arrayNorm_reindex e]
  refine congrArg _ (funext fun ⟨w,v,b⟩ => ?_)
  let W (n : ℕ) (w : Fin n → Fin 3) : List (Fin 4) := (List.ofFn w).map Fin.succ
  have h₁ : jet C r (grad C U) p (w,v 0,b) = _ :=
    words_words C (W r) (fun i : Fin 3 => [i.succ]) p w (v 0) b
  have h₂ : jet C r (jet C 1 U) p (w,v,b) = _ := words_words C (W r) (W 1) p w v b
  refine h₁.trans (.trans ?_ h₂.symm)
  simp only [W]
  rw [List.ofFn_succ,List.ofFn_zero]
  rfl

/-- The sum of `|d^rU| |d^sV| |d^kW|` with `r+s+k` fixed. -/
def cubic (r : ℕ) (U : M → κ → ℝ) (V : M → κ' → ℝ) (W : M → κ'' → ℝ) (p : M) : ℝ :=
  ∑ e ∈ Finset.antidiagonal r, ∑ e' ∈ Finset.antidiagonal e.2,
    arrayNorm (jet C e.1 U p) * arrayNorm (jet C e'.1 V p) * arrayNorm (jet C e'.2 W p)

theorem leibniz_nonneg (r : ℕ) (U : M → κ → ℝ) (V : M → κ' → ℝ) (p : M) :
    0 ≤ leibniz C r U V p := Finset.sum_nonneg fun _ _ => jetPair_nonneg C U V p _

theorem cubic_nonneg (r : ℕ) (U : M → κ → ℝ) (V : M → κ' → ℝ) (W : M → κ'' → ℝ) (p : M) :
    0 ≤ cubic C r U V W p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _)) (arrayNorm_nonneg _)

/-- One summand of a sum over three indices with fixed total. -/
theorem le_antidiagonal {f : ℕ → ℕ → ℕ → ℝ} (hf : ∀ i k l, 0 ≤ f i k l) {r i k l : ℕ}
    (h : i + k + l = r) : f i k l ≤
      ∑ e ∈ Finset.antidiagonal r, ∑ e' ∈ Finset.antidiagonal e.2, f e.1 e'.1 e'.2 := by
  have h₁ : (k,l) ∈ Finset.antidiagonal (k + l) := Finset.mem_antidiagonal.mpr rfl
  have h₂ : (i,k + l) ∈ Finset.antidiagonal r := Finset.mem_antidiagonal.mpr (by
    dsimp only
    omega)
  refine (Finset.single_le_sum (f := fun e' : ℕ × ℕ => f i e'.1 e'.2) (fun e' _ => hf _ _ _)
    h₁).trans ?_
  exact Finset.single_le_sum
    (f := fun e : ℕ × ℕ => ∑ e' ∈ Finset.antidiagonal e.2, f e.1 e'.1 e'.2)
    (fun e _ => Finset.sum_nonneg fun e' _ => hf _ _ _) h₂

theorem le_cubic {r i k l : ℕ} (h : i + k + l = r) (U : M → κ → ℝ) (V : M → κ' → ℝ)
    (W : M → κ'' → ℝ) (p : M) :
    arrayNorm (jet C i U p) * arrayNorm (jet C k V p) * arrayNorm (jet C l W p) ≤
      cubic C r U V W p := by
  let u (n : ℕ) : ℝ := arrayNorm (jet C n U p)
  let v (n : ℕ) : ℝ := arrayNorm (jet C n V p)
  let w (n : ℕ) : ℝ := arrayNorm (jet C n W p)
  have hu (n : ℕ) : 0 ≤ u n := arrayNorm_nonneg _
  have hv (n : ℕ) : 0 ≤ v n := arrayNorm_nonneg _
  have hw (n : ℕ) : 0 ≤ w n := arrayNorm_nonneg _
  exact le_antidiagonal (f := fun i k l => u i * v k * w l)
    (fun i k l => mul_nonneg (mul_nonneg (hu i) (hv k)) (hw l)) h

/-- The derivatives of a product of three arrays. -/
theorem jet_cubic {U : M → κ → ℝ} {V : M → κ' → ℝ} {W : M → κ'' → ℝ} (hU : SmoothArray I U)
    (hV : SmoothArray I V) (hW : SmoothArray I W) (r : ℕ) (p : M) :
    arrayNorm (jet C r (tensorField U (tensorField V W)) p) ≤
      (3 ^ r * (Fintype.card κ * Fintype.card (κ' × κ'')) * 2 ^ r *
        (3 ^ r * (Fintype.card κ' * Fintype.card κ'') * 2 ^ r) : ℕ) * cubic C r U V W p := by
  rw [Nat.cast_mul,mul_assoc]
  refine (jet_tensor C hU (hV.tensor hW) r p).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [leibniz,cubic,Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hr : e.2 ≤ r := by
    have := Finset.mem_antidiagonal.mp he
    omega
  have h₁ : jetPair C U (tensorField V W) p e ≤ arrayNorm (jet C e.1 U p) *
      ((3 ^ e.2 * (Fintype.card κ' * Fintype.card κ'') * 2 ^ e.2 : ℕ) * leibniz C e.2 V W p) :=
    mul_le_mul_of_nonneg_left (jet_tensor C hV hW e.2 p) (arrayNorm_nonneg _)
  refine h₁.trans ?_
  have h₂ : ((3 ^ e.2 * (Fintype.card κ' * Fintype.card κ'') * 2 ^ e.2 : ℕ) : ℝ) ≤
      (3 ^ r * (Fintype.card κ' * Fintype.card κ'') * 2 ^ r : ℕ) := by
    gcongr <;> norm_num
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (leibniz_nonneg C _ V W p))
    (arrayNorm_nonneg _)).trans_eq ?_
  rw [mul_left_comm,leibniz,Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun e' _ => (mul_assoc _ _ _).symm)

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {e : N → M}
  (L : Level I J t s e)

include L in
omit [Fintype κ] in
/-- The spatial jets on a leaf depend only on the values on the leaf. -/
theorem jet_restrict {U V : M → κ → ℝ} (hU : SmoothArray I U) (hV : SmoothArray I V)
    (h : ∀ x, U (e x) = V (e x)) (r : ℕ) (x : N) : jet C r U (e x) = jet C r V (e x) := by
  funext ⟨w,b⟩
  rw [jet_apply,jet_apply]
  refine (composite_restrict C L _ (hU b) x).symm.trans (.trans ?_
    (composite_restrict C L _ (hV b) x))
  exact congrArg (fun f => composite J (C.leafE J e) (List.ofFn w) f x)
    (funext fun y => congrFun (h y) b)

include L in
/-- The products in the commutator with a word. -/
theorem value_le {j : ℕ} {a : Term} (ha : a.Orders j) {U : M → κ → ℝ} (hU : SmoothArray I U)
    (b : κ) (x : N) : |leafValue C J e (fun y => U (e y) b) a x| ≤
      leibniz C j (spatialField C) (grad C U) (e x) +
        cubic C j (spatialField C) (spatialField C) U (e x) := by
  have hr (R : List (Fin 3)) (a : Fin 3 × Fin 3 × Fin 3) :
      |composite J (C.leafE J e) R (fun q => C.r a.1 (e q) a.2.1 a.2.2) x| ≤
        arrayNorm (jet C R.length (spatialField C) (e x)) :=
    (congrArg abs (composite_restrict C L R (C.smooth_A a.1.succ a.2.1.succ a.2.2.succ)
      x)).trans_le (word_le_jet C R (spatialField C) (e x) (a.1,a.2.1.succ,a.2.2.succ))
  have hf (S : List (Fin 3)) : |composite J (C.leafE J e) S (fun y => U (e y) b) x| ≤
      arrayNorm (jet C S.length U (e x)) :=
    (congrArg abs (composite_restrict C L S (hU b) x)).trans_le (word_le_jet C S U (e x) b)
  cases a with
  | one R a S =>
    obtain ⟨-,h₁,h₂⟩ := Term.orders_one.mp ha
    refine le_trans ?_ (le_add_of_nonneg_right (cubic_nonneg C _ _ _ _ _))
    refine le_trans ?_ (jetPair_le C (r := j) (e := (R.length,S.length - 1)) (by
      dsimp only
      omega) (spatialField C) (grad C U) (e x))
    have h := jet_gradient C U (S.length - 1) (e x)
    rw [Nat.sub_add_cancel h₁] at h
    refine le_of_le_of_eq ?_ (congrArg (arrayNorm (jet C R.length (spatialField C) (e x)) * ·)
      h.symm)
    exact (abs_mul _ _).trans_le (mul_le_mul (hr R a) (hf S) (abs_nonneg _) (arrayNorm_nonneg _))
  | two R₁ a R₂ b' S =>
    obtain ⟨h₁,h₂⟩ := Term.orders_two.mp ha
    refine le_trans ?_ (le_add_of_nonneg_left (leibniz_nonneg C _ _ _ _))
    refine le_trans ?_ (le_cubic C h₂ (spatialField C) (spatialField C) U (e x))
    exact (abs_mul _ _).trans_le (mul_le_mul ((abs_mul _ _).trans_le
      (mul_le_mul (hr R₁ a) (hr R₂ b') (abs_nonneg _) (arrayNorm_nonneg _))) (hf S)
        (abs_nonneg _) (mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _)))

/-- The Laplacian of a jet on a leaf. -/
theorem laplacian_jet (κ : Type*) [Fintype κ] (r : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {E : Type u₁} {H : Type u₂} {M : Type u₃} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t) {K : Type u₄} {N : Type u₅} [TopologicalSpace K] [TopologicalSpace N]
      [ChartedSpace K N] {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ}
      {e : N → M} (_ : Level I J t s e) {U : M → κ → ℝ}, SmoothArray I U → ∀ x,
        arrayNorm (lapField C (jet C r U) (e x)) ≤ c * (arrayNorm (jet C r (lapField C U) (e x)) +
          (leibniz C r (spatialField C) (grad C U) (e x) +
            cubic C r (spatialField C) (spatialField C) U (e x))) := by
  choose k hk hc using fun w : Fin r → Fin 3 =>
    leaf_word_commutator.{u₅,u₁,u₂,u₃,u₄} (List.ofFn w)
  let n (w : Fin r → Fin 3) : ℝ := (k w).sum fun _ b => |b|
  have hn (w : Fin r → Fin 3) : 0 ≤ n w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ a : (Fin r → Fin 3) × κ, (1 + n a.1),
    Finset.sum_nonneg fun a _ => add_nonneg zero_le_one (hn _),?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C K N _ _ _ J _ s e L U hU x
  have hT := add_nonneg (leibniz_nonneg C r (spatialField C) (grad C U) (e x))
    (cubic_nonneg C r (spatialField C) (spatialField C) U (e x))
  refine (Strategy.norm_le_sum _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  obtain ⟨w,b⟩ := a
  have hw : (List.ofFn w).length = r := List.length_ofFn
  have h₁ : lapField C (jet C r U) (e x) (w,b) =
      C.laplacian L (composite J (C.leafE J e) (List.ofFn w) fun y => U (e y) b) x := by
    have h : (fun q => jet C r U q (w,b)) = dW C (List.ofFn w) fun q => U q b :=
      funext fun q => jet_apply C r q w b
    refine (congrArg (fun f => C.lap f (e x)) h).trans
      ((C.lap_leaf L (dW_smooth C (List.ofFn w) (hU b)) x).trans ?_)
    exact congrArg (fun f => C.laplacian L f x)
      (funext fun y => (composite_restrict C L (List.ofFn w) (hU b) y).symm)
  have h₂ : jet C r (lapField C U) (e x) (w,b) =
      composite J (C.leafE J e) (List.ofFn w) (C.laplacian L fun y => U (e y) b) x := by
    refine (jet_apply C r (e x) w b).trans
      ((composite_restrict C L (List.ofFn w) ((hU.lapField) b) x).symm.trans ?_)
    exact congrArg (fun f => composite J (C.leafE J e) (List.ofFn w) f x)
      (funext fun y => C.lap_leaf L (hU b) y)
  have h₃ := hc w C L ((hU b).comp L.extension) x
  have h₄ : lapField C (jet C r U) (e x) (w,b) = jet C r (lapField C U) (e x) (w,b) +
      (k w).sum fun a b' => b' * leafValue C J e (fun y => U (e y) b) a x := by
    rw [h₁,h₂,← sub_eq_iff_eq_add']
    exact h₃
  rw [h₄]
  have h₅ : |jet C r (lapField C U) (e x) (w,b)| ≤ arrayNorm (jet C r (lapField C U) (e x)) :=
    Strategy.entry_le_norm _ (w,b)
  have h₆ : |(k w).sum fun a b' => b' * leafValue C J e (fun y => U (e y) b) a x| ≤
      n w * (leibniz C r (spatialField C) (grad C U) (e x) +
        cubic C r (spatialField C) (spatialField C) U (e x)) := by
    change |∑ a ∈ (k w).support, k w a * leafValue C J e (fun y => U (e y) b) a x| ≤
      (∑ a ∈ (k w).support, |k w a|) * _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h := hk w a ha
    rw [hw] at h
    exact value_le C L h hU b x
  have h₇ := arrayNorm_nonneg (jet C r (lapField C U) (e x))
  refine (abs_add_le _ _).trans ((add_le_add h₅ h₆).trans ?_)
  nlinarith [mul_nonneg (hn w) h₇]

end Curvature.Recovery
