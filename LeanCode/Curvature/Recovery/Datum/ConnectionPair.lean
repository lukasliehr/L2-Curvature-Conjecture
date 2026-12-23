import Curvature.Recovery.Datum.CurlPrincipal
import Curvature.Recovery.Datum.Targets
import Curvature.Recovery.Datum.TimeRows

/-!
# Skew gradients for the two contracted products

Lemma `st:fd178-1:connection-pair`. The coefficients `U^ν` of a generator (Q) are the entries of
`d_I A` or skew combinations of the derivatives of one scalar. The definition of the remainder
`E_I = d_I A - curl (d_I B)` turns them into sums of at most three skew gradients of entries of
`d^h B`. The error is an entry of `E_I`, where the bracket formula moves the first letter in front,
or a signed entry of `dE_I`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery

open Connection (Mat Setting)
open DivCurl (arrayNorm arrayNorm_nonneg)
open LapseWords (dW)
open Optical.FixedFace (Dominated)
open WeylArray (epsilon)

/-! ### The remainder with a further letter -/

section Bracket

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {B : Fin 3 → M → Mat}

theorem spatialBracket_le (s u j : Fin 3) (p : M) :
    |spatialBracket C s u j p| ≤ 2 * arrayNorm (spatialField C p) := by
  have h (s u : Fin 3) : |C.r s p j u| ≤ arrayNorm (spatialField C p) :=
    entry_length (spatialField C p) (s,j.succ,u.succ)
  calc |spatialBracket C s u j p| ≤ |C.r s p j u| + |C.r u p j s| := abs_sub _ _
    _ ≤ _ := by linarith [h s u,h u s]

theorem triple_sum_le (c : Fin 3 → Fin 3 → Fin 3 → ℝ) {K : ℝ} (h : ∀ i j k, |c i j k| ≤ K) :
    |∑ i, ∑ j, ∑ k, c i j k| ≤ 27 * K := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 9 * K)
    fun i _ => ?_).trans_eq (by simp; ring))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 3 * K)
    fun j _ => ?_).trans_eq (by simp; ring))
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => K)
    fun k _ => h i j k).trans_eq (by simp))

variable (hB : ∀ l α β, SmoothScalar I fun p => B l p α β)
include hB

/-- `E_{iJ} - d_i E_J` consists of the brackets of `d_i` with the derivatives of the curl. -/
theorem error_cons (i : Fin 3) (J : List (Fin 3)) (a : Fin 3 × Fin 4 × Fin 4) (p : M) :
    wordError C B (i :: J) p a - C.d (fun q => wordError C B J q a) p i =
      -∑ k, ∑ l, ∑ j, epsilon a.1 k l * (spatialBracket C k i j p *
        C.d (dW C J fun q => matrices B q (l,a.2)) p j) := by
  have hf (l : Fin 3) : SmoothScalar I (dW C J fun q => matrices B q (l,a.2)) :=
    dW_smooth C J (hB l a.2.1 a.2.2)
  have hd (l k : Fin 3) := (hf l).directional (C.smooth k.succ)
  have hA : SmoothScalar I (dW C J fun q => matrices C.spatialA q a) :=
    dW_smooth C J (C.smooth_A a.1.succ a.2.1 a.2.2)
  have hc (k : Fin 3) : SmoothScalar I fun q => ∑ l, epsilon a.1 k l *
      C.d (dW C J fun q => matrices B q (l,a.2)) q k :=
    SmoothScalar.sum _ fun l => (SmoothScalar.constant _).mul (hd l k)
  have h₁ : C.d (fun q => wordError C B J q a) p i =
      C.d (dW C J fun q => matrices C.spatialA q a) p i - ∑ k, ∑ l, epsilon a.1 k l *
        C.d (fun q => C.d (dW C J fun q => matrices B q (l,a.2)) q k) p i := by
    refine (dW_sub C [i] hA (SmoothScalar.sum _ hc) p).trans (congrArg (_ - ·) ?_)
    refine (dW_sum C [i] Finset.univ hc p).trans (Finset.sum_congr rfl fun k _ => ?_)
    refine (dW_sum C [i] Finset.univ (fun l => (SmoothScalar.constant _).mul (hd l k)) p).trans
      (Finset.sum_congr rfl fun l _ => ?_)
    exact dW_const_mul C [i] _ (hd l k) p
  have h₂ : wordError C B (i :: J) p a = C.d (dW C J fun q => matrices C.spatialA q a) p i -
      ∑ k, ∑ l, epsilon a.1 k l *
        C.d (fun q => C.d (dW C J fun q => matrices B q (l,a.2)) q i) p k := rfl
  rw [h₁,h₂,sub_sub_sub_cancel_left,← neg_sub,← Finset.sum_sub_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_sub,spatial_exchange C k i (hf l) p,Finset.mul_sum]

/-- The pointwise bound of the remainder of a word by the one without the first letter. -/
theorem error_cons_le (i : Fin 3) (J : List (Fin 3)) (a : Fin 3 × Fin 4 × Fin 4) (p : M) :
    |wordError C B (i :: J) p a| ≤ |C.d (fun q => wordError C B J q a) p i| +
      54 * arrayNorm (tensorField (spatialField C) (jet C (J.length + 1) (matrices B)) p) := by
  have h (k l j : Fin 3) : |epsilon a.1 k l * (spatialBracket C k i j p *
      C.d (dW C J fun q => matrices B q (l,a.2)) p j)| ≤
        2 * arrayNorm (tensorField (spatialField C) (jet C (J.length + 1) (matrices B)) p) := by
    rw [tensor_length,abs_mul,abs_mul]
    exact ((mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (ForcingModel.epsilon_le _ _ _)).trans (mul_le_mul (spatialBracket_le C k i j p)
        (word_le_jet C (j :: J) (matrices B) p (l,a.2)) (abs_nonneg _)
          (mul_nonneg zero_le_two (arrayNorm_nonneg _)))).trans_eq (mul_assoc _ _ _)
  have h₁ := triple_sum_le _ h
  rw [← abs_neg,← error_cons C hB i J a p] at h₁
  have h₂ := abs_sub_abs_le_abs_sub (wordError C B (i :: J) p a)
    (C.d (fun q => wordError C B J q a) p i)
  linarith

omit hB in
/-- The first derivatives of the remainders are entries of `dE_j`. -/
theorem error_derive_le (i : Fin 3) (J : List (Fin 3)) (a : Fin 3 × Fin 4 × Fin 4) (p : M) :
    |C.d (fun q => wordError C B J q a) p i| ≤ arrayNorm (jet C 1 (jetError C B J.length) p) := by
  have h := word_le_jet C [i] (jetError C B J.length) p (J.get,a)
  have he : (fun q => jetError C B J.length q (J.get,a)) = fun q => wordError C B J q a :=
    funext fun q => by rw [jetError,List.ofFn_get]
  rw [he] at h
  exact h

end Bracket

/-! ### Constant skew matrices -/

/-- `Ω^{pν} = δ_{pi} δ_{νj} - δ_{pj} δ_{νi}` -/
def pairMatrix (i j p ν : Fin 3) : ℝ :=
  (if p = i then 1 else 0) * (if ν = j then 1 else 0) -
    (if p = j then 1 else 0) * if ν = i then 1 else 0

theorem pairMatrix_skew (i j p ν : Fin 3) : pairMatrix i j p ν = -pairMatrix i j ν p := by
  unfold pairMatrix
  ring

theorem pairMatrix_length (i j : Fin 3) : ∑ p, ∑ ν, pairMatrix i j p ν ^ 2 ≤ 2 := by
  fin_cases i <;> fin_cases j <;> simp [pairMatrix,Fin.sum_univ_three] <;> norm_num

theorem pairMatrix_sum (i j : Fin 3) (x : Fin 3 → ℝ) (ν : Fin 3) :
    ∑ p, pairMatrix i j p ν * x p = (if ν = j then x i else 0) - if ν = i then x j else 0 := by
  simp [pairMatrix,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem pair_sum (i j : Fin 3) (x y : Fin 3 → ℝ) :
    ∑ ν, ((if ν = j then x i else 0) - if ν = i then x j else 0) * y ν = x i * y j - x j * y i := by
  simp [sub_mul,Finset.sum_sub_distrib]

theorem epsilon_skew (b p ν : Fin 3) : epsilon ν p b = -epsilon p ν b := by
  fin_cases b <;> fin_cases p <;> fin_cases ν <;> simp [epsilon,barL,barR]

theorem epsilon_length (b : Fin 3) : ∑ p, ∑ ν, epsilon ν p b ^ 2 ≤ 2 := by
  fin_cases b <;> simp [epsilon,barL,barR,Fin.sum_univ_three] <;> norm_num

theorem epsilon_sum (l : Fin 3) (z : Fin 3 → Fin 3 → ℝ) :
    ∑ k, ∑ b, epsilon l k b * z k b = z (barL l) (barR l) - z (barR l) (barL l) := by
  fin_cases l <;> simp [epsilon,barL,barR,Fin.sum_univ_three] <;> ring

/-! ### The form of a generator -/

namespace Generators

section Inputs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) (B : Fin 3 → M → Mat)

/-- `F` is a generator (Q) at order `m`, and `ψ = d^s Y` or `ψ = d^s A` is its second input. -/
def SecondInput (m s : ℕ) (ψ F : M → ℝ) : Prop :=
  (∃ (V W : List (Fin 3)) (α β : Fin 4), V.length + W.length = m ∧ W.length = s ∧
    ∃ y ∈ receivers C B, ψ = dW C W y ∧
      F = fun p => ∑ j, dW C V (spatialEntry C α β j) p * C.d ψ p j) ∨
  ∃ (V W : List (Fin 3)) (i j : Fin 3), V.length + W.length + 1 = m ∧ W.length = s ∧
    ∃ w ∈ C.family .space ∪ C.dSet (triple B), ∃ y ∈ C.family .space, ψ = dW C W y ∧
      F = fun p => C.d (dW C V w) p i * C.d ψ p j - C.d (dW C V w) p j * C.d ψ p i

theorem mem_contractions_iff {m : ℕ} {F : M → ℝ} :
    F ∈ contractions C B m ↔ ∃ s ψ, SecondInput C B m s ψ F := by
  constructor
  · rintro (⟨V,W,α,β,h,y,hy,rfl⟩ | ⟨V,W,i,j,h,w,hw,y,hy,rfl⟩)
    · exact ⟨_,_,.inl ⟨V,W,α,β,h,rfl,y,hy,rfl,rfl⟩⟩
    · exact ⟨_,_,.inr ⟨V,W,i,j,h,rfl,w,hw,y,hy,rfl,rfl⟩⟩
  · rintro ⟨s,ψ,⟨V,W,α,β,h,-,y,hy,rfl,rfl⟩ | ⟨V,W,i,j,h,-,w,hw,y,hy,rfl,rfl⟩⟩
    · exact .inl ⟨V,W,α,β,h,y,hy,rfl⟩
    · exact .inr ⟨V,W,i,j,h,w,hw,y,hy,rfl⟩

variable {C B} in
/-- The order of the second input is at most `m`. -/
theorem SecondInput.order_le {m s : ℕ} {ψ F : M → ℝ} (h : SecondInput C B m s ψ F) : s ≤ m := by
  rcases h with ⟨V,W,-,-,h,rfl,-⟩ | ⟨V,W,-,-,h,rfl,-⟩ <;> omega

end Inputs

end Generators

namespace ForcingModel

open Generators

variable {κ : ForcingConstants} {m : ℕ}

/-- The second input of a generator is one of the targets of `st:fd178-1:targets`. -/
theorem second_input_target (x : ForcingModel.{u₁,u₂,u₃} κ m) {s : ℕ} {ψ F : x.M → ℝ}
    (h : SecondInput x.C x.B.B m s ψ F) : ψ ∈ x.targets s := by
  have hA {f : x.M → ℝ} (hf : f ∈ x.C.family .space) (W : List (Fin 3)) :
      dW x.C W f ∈ x.targets W.length := by
    rw [x.C.family_space] at hf
    obtain ⟨l,α,β,rfl⟩ := hf
    exact ⟨W,l,α,β,.inr (.inl ⟨rfl,rfl⟩)⟩
  rcases h with ⟨V,W,α,β,-,rfl,y,(hy | ⟨i,_,⟨l,γ,δ,rfl⟩,rfl⟩) | ⟨_,⟨l,γ,δ,rfl⟩,rfl⟩,rfl,-⟩ |
    ⟨V,W,i,j,-,rfl,w,-,y,hy,rfl,-⟩
  · exact hA hy W
  · exact ⟨W ++ [i],l,γ,δ,.inl ⟨by simp,(dW_append x.C [i] W _).symm⟩⟩
  · exact ⟨W,l,γ,δ,.inr (.inr ⟨rfl,rfl⟩)⟩
  · exact hA hy W

/-- The form of a generator (Q) in `st:fd178-1:connection-pair`: `F = ∑_ν U^ν d_ν ψ` where
`U^ν = ∑_k ∑_p Ω_k^{pν} d_p χ_k + R^ν` with at most three constant skew matrices `Ω_k` and entries
`χ_k` of `d^h B`. -/
structure SkewForm (x : ForcingModel.{u₁,u₂,u₃} κ m) (h : ℕ) (ψ F : x.M → ℝ) (c : ℝ) where
  /-- the number of skew gradients -/
  q : ℕ
  Ω : Fin q → Fin 3 → Fin 3 → ℝ
  /-- the word and the entry of `B` -/
  entry : Fin q → (Fin h → Fin 3) × Fin 3 × Fin 4 × Fin 4
  R : Fin 3 → x.M → ℝ
  count : 1 ≤ q ∧ q ≤ 3
  skew : ∀ k p ν, Ω k p ν = -Ω k ν p
  /-- `|Ω_k| ≤ √2` -/
  length : ∀ k, ∑ p, ∑ ν, Ω k p ν ^ 2 ≤ 2
  smooth : ∀ ν, SmoothScalar x.I (R ν)
  form : F = fun p => ∑ ν, (∑ k, ∑ l, Ω k l ν *
    x.C.d (fun q => jet x.C h x.B' q (entry k)) p l + R ν p) * x.C.d ψ p ν
  low : h = 0 → ∀ ν, x.leaves.mixed 2 ⊤ (single (R ν)) ≤ x.P.slab.sizeK x.K x.B
  high : 1 ≤ h → ∀ ν, x.leaves.mixed ⊤ 3 (single (R ν)) ≤
    ENNReal.ofReal c * (x.eta * x.H' (h - 1))

theorem bracket_row {j : ℕ} (hj : j ≤ m) : LeafBound 3 0 (fun x : ForcingModel.{u₁,u₂,u₃} κ m =>
    tensorField x.A (jet x.C (j + 1) x.B')) fun x => x.eta * x.H' j := by
  have h₆ : LeafBound 6 0 (fun x : ForcingModel.{u₁,u₂,u₃} κ m => jet x.C (j + 1) x.B')
      fun x => x.H' j :=
    Dominated.le_of (fun y => (by rw [jets_jet,zero_add])) (B_six hj)
  refine .tensor (by norm_num) (fun x => x.smooth_A) (fun x => x.smooth_B'.jet (j + 1))
    fun a b hab => ?_
  obtain ⟨rfl,rfl⟩ : a = 0 ∧ b = 0 := by omega
  exact ⟨6,6,Leafwise.exponent_two (by simp) (by simp) (by simp) (by norm_num),_,_,
    A_low (by simp),h₆,.of_le fun x => le_rfl⟩

/-- The norm of all the errors of order `j`. The derivative `dE_j` is bounded by (ii) and (iv), and
the bracket terms by the exponents `(6,6)`. -/
theorem error_constant (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (x : ForcingModel.{u₁,u₂,u₃} κ m) (j : ℕ), j ≤ m → ∀ R : x.M → ℝ,
      (∀ p, |R p| ≤ 2 * arrayNorm (jet x.C 1 (x.remainderArray j) p) +
        54 * arrayNorm (tensorField x.A (jet x.C (j + 1) x.B') p)) →
      x.leaves.mixed ⊤ 3 (single R) ≤ ENNReal.ofReal c * (x.eta * x.H' j) := by
  have key (j : Fin (m + 1)) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (x : ForcingModel.{u₁,u₂,u₃} κ m) (R : x.M → ℝ),
      (∀ p, |R p| ≤ 2 * arrayNorm (jet x.C 1 (x.remainderArray j) p) +
        54 * arrayNorm (tensorField x.A (jet x.C (j + 1) x.B') p)) →
      x.leaves.mixed ⊤ 3 (single R) ≤ ENNReal.ofReal c * (x.eta * x.H' j) := by
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.isLt
    have hs := fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.smooth_remainderArray j
    have r₁ : LeafBound 3 1 (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.remainderArray j)
        fun x => x.eta * x.H' j :=
      .of_meet (ps := [2,3]) hs (by norm_num) (by simp)
        ((error_slices hj).le_of fun x => le_self_add)
    obtain ⟨c₁,hc₁,h₁⟩ := Dominated.bound r₁
    obtain ⟨c₂,hc₂,h₂⟩ := Dominated.bound (bracket_row.{u₁,u₂,u₃} (κ := κ) hj)
    refine ⟨2 * c₁ + 54 * c₂,by linarith,fun x R hR => ?_⟩
    refine (x.leaves.mixed_le_sup x.width_le ⊤ 3 _).trans (iSup_le fun s => ?_)
    have h := combined_norm (μ := x.leaves.measure s) (p := 3) (c := 2) (d := 54) (by norm_num)
      (by norm_num) (by norm_num) (x.leaf_measurable (r := 1) (hs x) s)
      (x.leaf_measurable (r := 0) (x.smooth_A.tensor (x.smooth_B'.jet (C := x.C) (j + 1))) s)
      (f := fun z => arrayNorm (single R (x.leaves.map s z))) fun z => by
        rw [Real.norm_of_nonneg (arrayNorm_nonneg _),jet_zero,single_length]
        exact hR _
    refine h.trans ((add_le_add (mul_le_mul_right (h₁ ⟨x,s⟩) _)
      (mul_le_mul_right (h₂ ⟨x,s⟩) _)).trans_eq ?_)
    rw [ENNReal.ofReal_add (by linarith) (by linarith),ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul (by norm_num),add_mul,mul_assoc,mul_assoc]
  choose c hc₁ hc using key
  obtain ⟨C,hC⟩ := Finite.exists_le c
  refine ⟨C,(hc₁ 0).trans (hC 0),fun x j hj R hR => ?_⟩
  exact (hc ⟨j,Nat.lt_succ_of_le hj⟩ x R hR).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hC _)) _)

/-! ### The two families -/

section Forms

variable (x : ForcingModel.{u₁,u₂,u₃} κ m) {c : ℝ} (hc : ∀ j, j ≤ m → ∀ R : x.M → ℝ,
  (∀ p, |R p| ≤ 2 * arrayNorm (jet x.C 1 (x.remainderArray j) p) +
    54 * arrayNorm (tensorField x.A (jet x.C (j + 1) x.B') p)) →
  x.leaves.mixed ⊤ 3 (single R) ≤ ENNReal.ofReal c * (x.eta * x.H' j))

theorem mixed_null (q p : ℝ≥0∞) : x.leaves.mixed q p (single fun _ => 0) = 0 := by
  have h (s : x.K.interval) : x.leaves.slice p (single fun _ => 0) s = 0 := by
    rw [Leaves.slice]
    simp only [single_length,abs_zero]
    exact eLpNorm_zero
  rw [Leaves.mixed,show x.leaves.slice p (single fun _ => 0) = 0 from funext h]
  exact eLpNorm_zero

theorem jet_word (V : List (Fin 3)) (b : Fin 3 × Fin 4 × Fin 4) :
    (fun q => jet x.C V.length x.B' q (V.get,b)) = dW x.C V fun q => x.B' q b :=
  funext fun q => by rw [jet_apply,List.ofFn_get]

include hc in
/-- The contracted products, with the matrices `ε_{νpb}`, the scalars `d_V B_b` and the error
`E_{V,ν}`. -/
theorem contracted_form (V : List (Fin 3)) (α β : Fin 4) (hV : V.length ≤ m) (ψ : x.M → ℝ) :
    Nonempty (SkewForm x V.length ψ (fun p =>
      ∑ j, dW x.C V (spatialEntry x.C α β j) p * x.C.d ψ p j) c) :=
  ⟨{q := 3
    Ω := fun b p ν => epsilon ν p b
    entry := fun b => (V.get,b,α,β)
    R := fun ν p => wordError x.C x.B.B V p (ν,α,β)
    count := ⟨by norm_num,le_rfl⟩
    skew := epsilon_skew
    length := epsilon_length
    smooth := fun ν => wordError_smooth x.C x.B.smooth V (ν,α,β)
    form := by
      funext p
      refine Finset.sum_congr rfl fun ν _ => congrArg (· * x.C.d ψ p ν) ?_
      simp only [jet_word]
      rw [Finset.sum_comm]
      exact (add_sub_cancel (curl x.C (fun q c => dW x.C V (fun z => x.B' z c) q) p (ν,α,β))
        (dW x.C V (fun q => matrices x.C.spatialA q (ν,α,β)) p)).symm
    low := fun h ν => by
      obtain rfl := List.length_eq_zero_iff.mp h
      exact x.leaves.mixed_entry_le (curlError x.C x.B.B) (ν,α,β) 2 ⊤
    high := fun h ν => by
      obtain ⟨i,J,rfl⟩ := List.exists_cons_of_length_pos h
      rw [List.length_cons] at hV
      refine hc J.length (by omega) _ fun p => ?_
      have h₁ := error_cons_le x.C x.B.smooth i J (ν,α,β) p
      have h₂ := error_derive_le x.C (B := x.B.B) i J (ν,α,β) p
      have h₃ := arrayNorm_nonneg (jet x.C 1 (x.remainderArray J.length) p)
      linarith }⟩

/-- The skew products with a first input `dB`, without an error. -/
theorem gradient_form {h : ℕ} (w : Fin h → Fin 3) (b : Fin 3 × Fin 4 × Fin 4) (i j : Fin 3)
    (ψ : x.M → ℝ) : Nonempty (SkewForm x h ψ (fun p =>
      x.C.d (fun q => jet x.C h x.B' q (w,b)) p i * x.C.d ψ p j -
        x.C.d (fun q => jet x.C h x.B' q (w,b)) p j * x.C.d ψ p i) c) :=
  ⟨{q := 1
    Ω := fun _ => pairMatrix i j
    entry := fun _ => (w,b)
    R := fun _ _ => 0
    count := ⟨le_rfl,by norm_num⟩
    skew := fun _ => pairMatrix_skew i j
    length := fun _ => pairMatrix_length i j
    smooth := fun _ => SmoothScalar.constant 0
    form := funext fun p => by
      simp only [Finset.univ_unique,Finset.sum_singleton,add_zero,pairMatrix_sum,pair_sum]
    low := fun _ _ => (x.mixed_null 2 ⊤).trans_le bot_le
    high := fun _ _ => (x.mixed_null ⊤ 3).trans_le bot_le }⟩

/-- An entry of `d_V A` is a difference of two derivatives of entries of `d_V B` and an entry of the
remainder. -/
theorem spatial_word (V : List (Fin 3)) (l : Fin 3) (α β : Fin 4) (p : x.M) :
    dW x.C V (spatialEntry x.C α β l) p =
      jet x.C (V.length + 1) x.B' p (Fin.cons (barL l) V.get,barR l,α,β) -
        jet x.C (V.length + 1) x.B' p (Fin.cons (barR l) V.get,barL l,α,β) +
          wordError x.C x.B.B V p (l,α,β) := by
  have h (k b : Fin 3) : jet x.C (V.length + 1) x.B' p (Fin.cons k V.get,b,α,β) =
      x.C.d (dW x.C V fun q => x.B' q (b,α,β)) p k := by
    rw [jet_apply,List.ofFn_cons,List.ofFn_get]
    rfl
  rw [h,h,← epsilon_sum l fun k b => x.C.d (dW x.C V fun q => x.B' q (b,α,β)) p k]
  exact (add_sub_cancel (curl x.C (fun q c => dW x.C V (fun z => x.B' z c) q) p (l,α,β))
    (dW x.C V (fun q => matrices x.C.spatialA q (l,α,β)) p)).symm

include hc in
/-- The skew products with a first input `A_l`, with the two index pairs of `ε_{lkb}` and the error
from `dE_V`. -/
theorem spatial_form (V : List (Fin 3)) (l : Fin 3) (α β : Fin 4) (i j : Fin 3)
    (hV : V.length ≤ m) (ψ : x.M → ℝ) : Nonempty (SkewForm x (V.length + 1) ψ (fun p =>
      x.C.d (dW x.C V (spatialEntry x.C α β l)) p i * x.C.d ψ p j -
        x.C.d (dW x.C V (spatialEntry x.C α β l)) p j * x.C.d ψ p i) c) := by
  let e (q : x.M) : ℝ := wordError x.C x.B.B V q (l,α,β)
  have he : SmoothScalar x.I e := wordError_smooth x.C x.B.smooth V (l,α,β)
  have hd (k : Fin 3) : SmoothScalar x.I fun p => x.C.d e p k := he.directional (x.C.smooth k.succ)
  have hj (b) : SmoothScalar x.I fun q => jet x.C (V.length + 1) x.B' q b :=
    x.smooth_B'.jet (V.length + 1) b
  have hs (p : x.M) (k : Fin 3) : x.C.d (dW x.C V (spatialEntry x.C α β l)) p k =
      x.C.d (fun q => jet x.C (V.length + 1) x.B' q (Fin.cons (barL l) V.get,barR l,α,β)) p k -
        x.C.d (fun q => jet x.C (V.length + 1) x.B' q (Fin.cons (barR l) V.get,barL l,α,β)) p k +
          x.C.d e p k := by
    rw [show dW x.C V (spatialEntry x.C α β l) = _ from funext (x.spatial_word V l α β)]
    refine (dW_add x.C [k] ((hj _).sub (hj _)) he p).trans (congrArg (· + x.C.d e p k) ?_)
    exact dW_sub x.C [k] (hj _) (hj _) p
  refine ⟨{
    q := 2
    Ω := ![pairMatrix i j,fun p ν => -pairMatrix i j p ν]
    entry := ![(Fin.cons (barL l) V.get,barR l,α,β),(Fin.cons (barR l) V.get,barL l,α,β)]
    R := fun ν p => (if ν = j then x.C.d e p i else 0) - if ν = i then x.C.d e p j else 0
    count := ⟨by norm_num,by norm_num⟩
    skew := fun k p ν => ?_
    length := fun k => ?_
    smooth := fun ν => ?_
    form := funext fun p => ?_
    low := fun h => (Nat.succ_ne_zero _ h).elim
    high := fun _ ν => hc V.length hV _ fun p => ?_ }⟩
  · fin_cases k
    · exact pairMatrix_skew i j p ν
    · exact congrArg Neg.neg (pairMatrix_skew i j p ν)
  · fin_cases k
    · exact pairMatrix_length i j
    · simpa using pairMatrix_length i j
  · refine SmoothScalar.sub ?_ ?_
    · by_cases h : ν = j
      · simpa only [h,if_true] using hd i
      · simpa only [h,if_false] using SmoothScalar.constant 0
    · by_cases h : ν = i
      · simpa only [h,if_true] using hd j
      · simpa only [h,if_false] using SmoothScalar.constant 0
  · rw [hs p i,hs p j,← pair_sum i j (fun k => _ - _ + _) (x.C.d ψ p)]
    refine Finset.sum_congr rfl fun ν _ => congrArg (· * x.C.d ψ p ν) ?_
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,neg_mul,Finset.sum_neg_distrib,
      pairMatrix_sum]
    split_ifs <;> ring
  · have h (k : Fin 3) := error_derive_le x.C (B := x.B.B) k V (l,α,β) p
    have h₁ : |(if ν = j then x.C.d e p i else 0) - if ν = i then x.C.d e p j else 0| ≤
        |x.C.d e p i| + |x.C.d e p j| := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> split_ifs <;> simp
    have h₂ := arrayNorm_nonneg (tensorField x.A (jet x.C (V.length + 1) x.B') p)
    have h₃ : |x.C.d e p i| ≤ _ := h i
    have h₄ : |x.C.d e p j| ≤ _ := h j
    linarith

end Forms

/-- **Lemma** `st:fd178-1:connection-pair`. Every generator (Q) with a second input `ψ` of order `s`
has the form of `SkewForm` with `h = m-s`, and one constant serves all data and all generators. -/
theorem connection_pair (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (x : ForcingModel.{u₁,u₂,u₃} κ m) (s h : ℕ), s + h = m → ∀ ψ F : x.M → ℝ,
      SecondInput x.C x.B.B m s ψ F → Nonempty (SkewForm x h ψ F c) := by
  obtain ⟨c,hc₁,hc⟩ := error_constant.{u₁,u₂,u₃} κ m
  refine ⟨c,hc₁,fun x s h hs ψ F hF => ?_⟩
  rcases hF with ⟨V,W,α,β,hV,rfl,y,-,-,rfl⟩ | ⟨V,W,i,j,hV,rfl,w,hw | hw,y,-,-,rfl⟩
  · obtain rfl : h = V.length := by omega
    exact x.contracted_form (hc x) V α β (by omega) ψ
  · obtain rfl : h = V.length + 1 := by omega
    rw [x.C.family_space] at hw
    obtain ⟨l,α,β,rfl⟩ := hw
    exact x.spatial_form (hc x) V l α β i j (by omega) ψ
  · obtain ⟨k,_,⟨l,α,β,rfl⟩,rfl⟩ := hw
    obtain ⟨w,hw⟩ := exists_word (W := V ++ [k]) (n := h) (by simp; omega)
    have he : dW x.C V (fun p => x.C.d (fun p => x.B.B l p α β) p k) =
        fun q => jet x.C h x.B' q (w,l,α,β) := funext fun q => by
      rw [jet_apply,← hw,dW_append]
      rfl
    rw [he]
    exact x.gradient_form w (l,α,β) i j ψ

end ForcingModel

end Curvature.Recovery
