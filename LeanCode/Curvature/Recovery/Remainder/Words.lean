import Curvature.Recovery.BoundedLists
import Curvature.Recovery.Datum.FrontLetter
import Curvature.Recovery.Remainder.Factors
import Curvature.Recovery.WordLinear

/-!
# The time derivatives of the jets of the curl remainder

For `st:a25-temporal-remainder:slice`. A derivative of `E_I = d_I A - curl (d_I B)` differs from
`E_{jI}` by commutators of two spatial derivatives of `d_I B`. Together with the time bracket this
gives a recursion for `D_r = TE_r - d^r w`, `w = TE₀`, in which `D_{r+1}` is a fixed linear map of
`dD_r` and of products of two factors.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Mat Setting)
open Connection.Words (composite)
open LapseWords (dW)

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {κ : Type*}

/-! ### The first letter of a word -/

/-- The first letter of a word of positive length and the remaining word. -/
def wordHead (r : ℕ) (a : (Fin (r + 1) → Fin 3) × κ) : Fin 3 × (Fin r → Fin 3) × κ :=
  (a.1 0,(Fin.tail a.1,a.2))

/-- The word with a new first letter. -/
def wordCons (r : ℕ) (a : Fin 3 × (Fin r → Fin 3) × κ) : (Fin (r + 1) → Fin 3) × κ :=
  (Fin.cons a.1 a.2.1,a.2.2)

theorem jet_step (r : ℕ) (U : M → κ → ℝ) :
    jet C (r + 1) U = fun p => LinearMap.funLeft ℝ ℝ (wordHead r) (grad C (jet C r U) p) := by
  funext p ⟨w,b⟩
  change composite I C.e ((List.ofFn w).map Fin.succ) (fun q => U q b) p = _
  rw [List.ofFn_succ]
  rfl

theorem jet_unstep (r : ℕ) (U : M → κ → ℝ) :
    grad C (jet C r U) = fun p => LinearMap.funLeft ℝ ℝ (wordCons r) (jet C (r + 1) U p) := by
  rw [jet_step]
  rfl

section Time

variable [Fintype κ] {U : M → κ → ℝ} (hU : SmoothArray I U)

omit [Fintype κ] in
theorem time_jet_zero (U : M → κ → ℝ) : time C (jet C 0 U) = jet C 0 (time C U) := by
  funext p ⟨w,b⟩
  change C.T (fun q => composite I C.e ((List.ofFn w).map Fin.succ) (fun z => U z b) q) p =
    composite I C.e ((List.ofFn w).map Fin.succ) (fun q => C.T (fun z => U z b) q) p
  rw [List.ofFn_zero]
  rfl

include hU

/-- `T d^(r+1)U` is a fixed linear map of the list of the time bracket for `d^rU`. -/
theorem time_jet_step (r : ℕ) : time C (jet C (r + 1) U) = fun p =>
    LinearMap.funLeft ℝ ℝ (wordHead r) (bracketSum (bracketList C (jet C r U) p)) := by
  rw [jet_step]
  funext p
  rw [TimeSource.time_linear C _ (hU.jet r).grad p,time_bracket_list C (hU.jet r)]

theorem time_grad_jet (r : ℕ) : time C (grad C (jet C r U)) = fun p =>
    LinearMap.funLeft ℝ ℝ (wordCons r) (time C (jet C (r + 1) U) p) := by
  rw [jet_unstep]
  exact funext fun p => TimeSource.time_linear C _ (hU.jet (r + 1)) p

end Time

/-! ### The remainders `E_r` -/

/-- The position of the entries of one word in the arrays `d^rA` and `d(d^rB)`. -/
def wordEntry (r : ℕ) (w : Fin r → Fin 3) :
    (Fin 3 × Fin 4 × Fin 4) ⊕ (Fin 3 × Fin 3 × Fin 4 × Fin 4) →
      ((Fin r → Fin 3) × Fin 3 × Fin 4 × Fin 4) ⊕ (Fin 3 × (Fin r → Fin 3) × Fin 3 × Fin 4 × Fin 4)
  | .inl b => .inl (w,b)
  | .inr b => .inr (b.1,(w,b.2))

/-- The coefficients of `E_r = d^rA - curl (d^rB)`. -/
def errorWords (r : ℕ) : (((Fin r → Fin 3) × Fin 3 × Fin 4 × Fin 4) ⊕
    (Fin 3 × (Fin r → Fin 3) × Fin 3 × Fin 4 × Fin 4) → ℝ) →ₗ[ℝ]
      (Fin r → Fin 3) × Fin 3 × Fin 4 × Fin 4 → ℝ :=
  LinearMap.pi fun a => LinearMap.proj a.2 ∘ₗ errorMap ∘ₗ LinearMap.funLeft ℝ ℝ (wordEntry r a.1)

theorem jetError_words (B : Fin 3 → M → Mat) (r : ℕ) : jetError C B r = fun p => errorWords r
    (joined (jet C r (spatialField C)) (grad C (jet C r (matrices B))) p) := by
  have h (U : M → Fin 3 × Fin 4 × Fin 4 → ℝ) (w : Fin r → Fin 3) (c : Fin 3 × Fin 4 × Fin 4) :
      (fun q => jet C r U q (w,c)) = dW C (List.ofFn w) fun q => U q c :=
    funext fun q => jet_apply C r q w c
  funext p ⟨w,b⟩
  have h₁ : joined (jet C r (spatialField C)) (grad C (jet C r (matrices B))) p ∘ wordEntry r w =
      joined (fun q c => dW C (List.ofFn w) (fun z => spatialField C z c) q)
        (grad C fun q c => dW C (List.ofFn w) (fun z => matrices B z c) q) p := by
    funext c
    rcases c with c | ⟨i,c⟩
    · exact congrFun (h (spatialField C) w c) p
    · exact congrArg (fun f : M → ℝ => C.d f p i) (h (matrices B) w c)
  exact (congrFun (congrArg errorMap h₁) b).symm

/-- The coefficients in the derivative of `E_r`. -/
def errorStep (r : ℕ) : ((Fin 3 × (Fin r → Fin 3) × Fin 3 × Fin 4 × Fin 4) ⊕
    ((Fin 3 × Fin 4 × Fin 4) × Fin 3 × (Fin r → Fin 3) × Fin 3 × Fin 4 × Fin 4) → ℝ) →ₗ[ℝ]
      (Fin (r + 1) → Fin 3) × Fin 3 × Fin 4 × Fin 4 → ℝ :=
  LinearMap.funLeft ℝ ℝ (Sum.inl ∘ wordHead r) +
    LinearMap.pi fun a => ∑ c : Fin 3 × Fin 3 × Fin 3, WeylArray.epsilon a.2.1 c.1 c.2.1 •
      (LinearMap.proj (.inr ((a.1 0,c.2.2.succ,c.1.succ),(c.2.2,(Fin.tail a.1,(c.2.1,a.2.2))))) -
        LinearMap.proj (.inr ((c.1,c.2.2.succ,(a.1 0).succ),(c.2.2,(Fin.tail a.1,(c.2.1,a.2.2))))))

theorem errorStep_apply (r : ℕ) (v : _ → ℝ) (a : (Fin (r + 1) → Fin 3) × Fin 3 × Fin 4 × Fin 4) :
    errorStep r v a = v (.inl (wordHead r a)) + ∑ m, ∑ l, WeylArray.epsilon a.2.1 m l * ∑ k,
      (v (.inr ((a.1 0,k.succ,m.succ),(k,(Fin.tail a.1,(l,a.2.2))))) -
        v (.inr ((m,k.succ,(a.1 0).succ),(k,(Fin.tail a.1,(l,a.2.2)))))) := by
  simp only [errorStep,LinearMap.add_apply,Pi.add_apply,LinearMap.pi_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.proj_apply,Fintype.sum_prod_type,smul_eq_mul,
    Finset.mul_sum]
  rfl

variable {B : Fin 3 → M → Mat} (hB : ∀ l u v, SmoothScalar I fun p => B l p u v)
include hB

/-- `E_{jI} = d_j E_I + [d_j,curl] d_I B`. -/
theorem jetError_step (r : ℕ) : jetError C B (r + 1) = fun p => errorStep r
    (joined (grad C (jetError C B r))
      (tensorField (spatialField C) (grad C (jet C r (matrices B)))) p) := by
  funext p ⟨w,i,b⟩
  rw [errorStep_apply]
  let W := List.ofFn (Fin.tail w)
  let f (l : Fin 3) : M → ℝ := dW C W fun q => matrices B q (l,b)
  have hf (l : Fin 3) : SmoothScalar I (f l) := dW_smooth C W (hB l b.1 b.2)
  have hd (l m : Fin 3) : SmoothScalar I fun q => C.d (f l) q m :=
    (hf l).directional (C.smooth m.succ)
  have hA : SmoothScalar I (dW C W fun q => matrices C.spatialA q (i,b)) :=
    dW_smooth C W (C.smooth_A i.succ b.1 b.2)
  have hs (m : Fin 3) : SmoothScalar I fun q => ∑ l, WeylArray.epsilon i m l * C.d (f l) q m :=
    .sum _ fun l => smooth_multiple _ (hd l m)
  have h₁ : jetError C B (r + 1) p (w,(i,b)) =
      C.d (dW C W fun q => matrices C.spatialA q (i,b)) p (w 0) -
        ∑ m, ∑ l, WeylArray.epsilon i m l * C.d (fun q => C.d (f l) q (w 0)) p m := by
    change wordError C B (List.ofFn w) p (i,b) = _
    rw [List.ofFn_succ]
    rfl
  have h₂ : grad C (jetError C B r) p (wordHead r (w,(i,b))) =
      C.d (dW C W fun q => matrices C.spatialA q (i,b)) p (w 0) -
        ∑ m, ∑ l, WeylArray.epsilon i m l * C.d (fun q => C.d (f l) q m) p (w 0) := by
    have he (i : Fin 4) : SmoothField I (C.e i) := C.smooth i
    refine (composite_sub he [(w 0).succ] hA (.sum _ hs) p).trans (congrArg₂ (· - ·) rfl ?_)
    refine (composite_sum he [(w 0).succ] Finset.univ hs p).trans
      (Finset.sum_congr rfl fun m _ => ?_)
    refine (composite_sum he [(w 0).succ] Finset.univ
      (fun l => smooth_multiple _ (hd l m)) p).trans (Finset.sum_congr rfl fun l _ => ?_)
    exact composite_const_mul he [(w 0).succ] _ (hd l m) p
  have h₃ (m l : Fin 3) : ∑ k, (spatialField C p (w 0,k.succ,m.succ) *
      grad C (jet C r (matrices B)) p (k,(Fin.tail w,(l,b))) -
        spatialField C p (m,k.succ,(w 0).succ) *
          grad C (jet C r (matrices B)) p (k,(Fin.tail w,(l,b)))) =
      C.d (fun q => C.d (f l) q m) p (w 0) - C.d (fun q => C.d (f l) q (w 0)) p m := by
    rw [spatial_exchange C (w 0) m (hf l) p]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_mul]
    refine congrArg₂ (· * ·) rfl ?_
    exact congrArg (fun f : M → ℝ => C.d f p k)
      (funext fun q => jet_apply C r q (Fin.tail w) (l,b))
  rw [h₁]
  refine .trans ?_ (congrArg₂ (· + ·) h₂.symm (Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun l _ => congrArg (WeylArray.epsilon i m l * ·) (h₃ m l).symm))
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring

omit hB in
/-- The difference `D_r = TE_r - d^r w` with `w = TE₀`. -/
def defect (B : Fin 3 → M → Mat) (r : ℕ) (p : M) (a : (Fin r → Fin 3) × Fin 3 × Fin 4 × Fin 4) :
    ℝ := time C (jetError C B r) p a - jet C r (time C (curlError C B)) p a

omit hB in
/-- The products `a TE_r` and `R dE_r` in the time bracket. -/
def defectList (B : Fin 3 → M → Mat) (r : ℕ) :=
  joined (tensorField (accelerationField C) (time C (jetError C B r)))
    (tensorField (bracketField C) (grad C (jetError C B r)))

omit hB in
theorem defect_zero (B : Fin 3 → M → Mat) : defect C B 0 = fun _ _ => 0 := by
  funext p ⟨w,b⟩
  have h : jetError C B 0 = jet C 0 (curlError C B) := by
    funext q ⟨w,b⟩
    change wordError C B (List.ofFn w) q b =
      composite I C.e ((List.ofFn w).map Fin.succ) (fun z => curlError C B z b) q
    rw [List.ofFn_zero]
    rfl
  rw [defect,h,time_jet_zero,sub_self]

/-- **The recursion for the differences.** -/
theorem defect_step (r : ℕ) : defect C B (r + 1) = fun p => errorStep r
    (joined (fun q => bracketSum (joined (grad C (defect C B r)) (defectList C B r) q))
      (fun q => tensorField (time C (spatialField C)) (grad C (jet C r (matrices B))) q +
        tensorField (spatialField C) (time C (grad C (jet C r (matrices B)))) q) p) := by
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  have hA := (fields_smooth C).1
  have hE := jetError_smooth C hB r
  have hw : SmoothArray I (time C (curlError C B)) := (curlError_smooth C hB).time
  funext p
  have h₁ : time C (jetError C B (r + 1)) p = errorStep r (Sum.elim
      (bracketSum (Sum.elim (grad C (time C (jetError C B r)) p) (defectList C B r p)))
        (tensorField (time C (spatialField C)) (grad C (jet C r (matrices B))) p +
          tensorField (spatialField C) (time C (grad C (jet C r (matrices B)))) p)) := by
    rw [jetError_step C hB r,TimeSource.time_linear C _
      (hE.grad.joined (hA.tensor (hb.jet r).grad)) p,TimeSource.time_joined,
      time_bracket_list C hE]
    refine congrArg (errorStep r) (congrArg₂ Sum.elim rfl (funext fun c => ?_))
    exact TimeSource.time_tensor C hA (hb.jet r).grad p c
  have h₂ : jet C (r + 1) (time C (curlError C B)) p = errorStep r (Sum.elim
      (bracketSum (Sum.elim (grad C (jet C r (time C (curlError C B))) p) 0)) 0) := by
    rw [jet_step]
    funext a
    rw [errorStep_apply]
    simp only [Sum.elim_inr,Pi.zero_apply,sub_zero,Finset.sum_const_zero,mul_zero,add_zero,
      Sum.elim_inl,bracketSum,LinearMap.add_apply,Pi.add_apply,gather_apply,LinearMap.funLeft_apply,
      Function.comp_apply]
  have h₃ : grad C (defect C B r) p =
      grad C (time C (jetError C B r)) p - grad C (jet C r (time C (curlError C B))) p := by
    funext ⟨i,a⟩
    exact composite_sub (fun i => C.smooth i) [i.succ] (hE.time a) (hw.jet r a) p
  have h₄ {ι ι' o : Type} (Φ : (ι ⊕ ι' → ℝ) →ₗ[ℝ] o → ℝ) (u u' : ι → ℝ) (v : ι' → ℝ) :
      Φ (Sum.elim u v) - Φ (Sum.elim u' 0) = Φ (Sum.elim (u - u') v) := by
    rw [← map_sub]
    refine congrArg Φ (funext fun c => ?_)
    rcases c with c | c
    · rfl
    · exact sub_zero (v c)
  change time C (jetError C B (r + 1)) p - jet C (r + 1) (time C (curlError C B)) p = _
  rw [h₁,h₂,h₄,h₄,← h₃]
  rfl

end Slab

end Curvature.Recovery
