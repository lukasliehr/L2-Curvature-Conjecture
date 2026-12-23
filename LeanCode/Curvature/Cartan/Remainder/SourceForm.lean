import Curvature.Cartan.Remainder.Divergence

/-!
# The source of the differentiated remainder in divergence form

Step 2 of `st:a20-cartan-remainder:window` with the products of step 3. For `w = TE₀` the source
of `Δw` is `div F + G` with `|F| ≤ c XU` and `|G| ≤ c (U² + XYU + X²Y² + |A||dA₀|Y)`. Here `X` is
the length of `A, dB, k, a`, `Y` contains also `𝒜, TB`, and `U` is the length of
`𝐑, dA, TA, d²B, dTB, w, dE₀`. The constant is chosen before the slab and the potential. In the
table of `st:a25-temporal-remainder:source` only `(d𝐑)dB`, `(dTA)dB`, `A d²TB` and `A dTA` have a
further derivative on an entry of `U`. The terms `k d²E₀` and `a dw` of the commutator are treated
in the same way, the second one with the lapse equation.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Cartan.Remainder

open Connection (Mat Setting)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Recovery

/-! ### Lengths of parts of an array -/

theorem subarray_le {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → κ} (he : Function.Injective e)
    (v : κ → ℝ) : arrayNorm (fun i => v (e i)) ≤ arrayNorm v := by
  refine le_of_sq_le_sq ?_ (arrayNorm_nonneg _)
  rw [arrayNorm_sq,arrayNorm_sq]
  exact (Finset.sum_map Finset.univ ⟨e,he⟩ fun k => v k ^ 2).ge.trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

section Parts

variable (C : Setting I g t) (p : M)

/-- `da` is a part of `dA₀`. -/
theorem acceleration_gradient_le :
    arrayNorm (grad C (accelerationField C) p) ≤ arrayNorm (grad C (temporalField C) p) := by
  have he : grad C (accelerationField C) p = fun a =>
      grad C (temporalField C) p (a.1,((),(0:Fin 4),a.2.succ)) := by
    rw [acceleration_projection C]
    rfl
  rw [he]
  refine subarray_le (e := fun a : Fin 3 × Fin 3 => (a.1,((),(0:Fin 4),a.2.succ))) ?_ _
  rintro ⟨i,l⟩ ⟨i',l'⟩ h
  simpa using h

/-- `dk` is, up to the sign, a part of `dA`. -/
theorem second_gradient_le :
    arrayNorm (grad C (secondField C) p) ≤ arrayNorm (grad C (spatialField C) p) := by
  have he : grad C (secondField C) p = fun a =>
      -grad C (spatialField C) p (a.1,(a.2.1,(0:Fin 4),a.2.2.succ)) := by
    rw [second_projection C]
    funext ⟨l,a⟩
    exact congrFun (words_linear C (fun i : Fin 3 => [i.succ]) secondMap (fields_smooth C).1 p l) a
  rw [he,length_neg fun a : Fin 3 × Fin 3 × Fin 3 =>
    grad C (spatialField C) p (a.1,(a.2.1,(0:Fin 4),a.2.2.succ))]
  refine subarray_le (e := fun a : Fin 3 × Fin 3 × Fin 3 =>
    (a.1,(a.2.1,(0:Fin 4),a.2.2.succ))) ?_ _
  rintro ⟨i,l,m⟩ ⟨i',l',m'⟩ h
  simpa using h

/-- `d𝒜` consists of `dA₀` and `dA`. -/
theorem connection_gradient_le : arrayNorm (grad C (connectionField C) p) ≤
    arrayNorm (grad C (temporalField C) p) + arrayNorm (grad C (spatialField C) p) := by
  refine le_of_sq_le_sq ?_ (add_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))
  have he : arrayNorm (grad C (connectionField C) p) ^ 2 =
      arrayNorm (grad C (temporalField C) p) ^ 2 + arrayNorm (grad C (spatialField C) p) ^ 2 := by
    rw [arrayNorm_sq,arrayNorm_sq,arrayNorm_sq,Fintype.sum_prod_type,Fintype.sum_prod_type,
      Fintype.sum_prod_type,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => (Fintype.sum_prod_type _).trans ?_
    rw [Fin.sum_univ_succ]
    exact congrArg₂ (· + ·) ((Fintype.sum_prod_type fun y : Unit × Fin 4 × Fin 4 =>
      grad C (temporalField C) p (i,y) ^ 2).trans (Fintype.sum_unique _)).symm
        (Fintype.sum_prod_type fun y : Fin 3 × Fin 4 × Fin 4 =>
          grad C (spatialField C) p (i,y) ^ 2).symm
  rw [he]
  nlinarith [arrayNorm_nonneg (grad C (temporalField C) p),
    arrayNorm_nonneg (grad C (spatialField C) p)]

end Parts

/-! ### The sizes -/

section Sizes

variable (C : Setting I g t) (B : Fin 3 → M → Mat) (p : M)

/-- `X = |A| + |dB| + |k| + |a|` -/
def lowX : ℝ := arrayNorm (spatialField C p) + arrayNorm (grad C (matrices B) p) +
  arrayNorm (secondField C p) + arrayNorm (accelerationField C p)

/-- `Y = X + |𝒜| + |TB|` -/
def lowY : ℝ :=
  lowX C B p + arrayNorm (connectionField C p) + arrayNorm (time C (matrices B) p)

/-- `U = |𝐑| + |dA| + |TA| + |d²B| + |dTB| + |TE₀| + |dE₀|` -/
def lowU : ℝ := arrayNorm (curvatureField C p) + arrayNorm (grad C (spatialField C) p) +
  arrayNorm (time C (spatialField C) p) + arrayNorm (jet C 2 (matrices B) p) +
  arrayNorm (grad C (time C (matrices B)) p) + arrayNorm (time C (curlError C B) p) +
  arrayNorm (grad C (curlError C B) p)

/-- The size `XU` of the one-form. -/
def fluxSize : ℝ := lowX C B p * lowU C B p

/-- The size `U² + XYU + X²Y² + |A||dA₀|Y` of the scalar source. -/
def sourceSize : ℝ := lowU C B p ^ 2 + lowX C B p * lowY C B p * lowU C B p +
  lowX C B p ^ 2 * lowY C B p ^ 2 +
    arrayNorm (spatialField C p) * arrayNorm (grad C (temporalField C) p) * lowY C B p

variable {C B p}

theorem lowX_nonneg : 0 ≤ lowX C B p :=
  add_nonneg (add_nonneg (add_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))
    (arrayNorm_nonneg _)) (arrayNorm_nonneg _)

theorem A_le : arrayNorm (spatialField C p) ≤ lowX C B p := by
  rw [lowX,add_assoc,add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (arrayNorm_nonneg _)
    (add_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _)))

theorem dB_le : arrayNorm (grad C (matrices B) p) ≤ lowX C B p := by
  rw [lowX,add_assoc]
  exact (le_add_of_nonneg_left (arrayNorm_nonneg _)).trans (le_add_of_nonneg_right
    (add_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _)))

theorem k_le : arrayNorm (secondField C p) ≤ lowX C B p := by
  rw [lowX]
  exact (le_add_of_nonneg_left (add_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))).trans
    (le_add_of_nonneg_right (arrayNorm_nonneg _))

theorem a_le : arrayNorm (accelerationField C p) ≤ lowX C B p :=
  le_add_of_nonneg_left (add_nonneg (add_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))
    (arrayNorm_nonneg _))

theorem X_le : lowX C B p ≤ lowY C B p := by
  rw [lowY,add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))

theorem lowY_nonneg : 0 ≤ lowY C B p := lowX_nonneg.trans X_le

theorem full_le : arrayNorm (connectionField C p) ≤ lowY C B p := by
  rw [lowY]
  exact (le_add_of_nonneg_left lowX_nonneg).trans (le_add_of_nonneg_right (arrayNorm_nonneg _))

theorem TB_le : arrayNorm (time C (matrices B) p) ≤ lowY C B p :=
  le_add_of_nonneg_left (add_nonneg lowX_nonneg (arrayNorm_nonneg _))

/-- All the terms of `U`. -/
theorem le_U : 0 ≤ lowU C B p ∧ arrayNorm (curvatureField C p) ≤ lowU C B p ∧
    arrayNorm (grad C (spatialField C) p) ≤ lowU C B p ∧
    arrayNorm (time C (spatialField C) p) ≤ lowU C B p ∧
    arrayNorm (jet C 2 (matrices B) p) ≤ lowU C B p ∧
    arrayNorm (grad C (time C (matrices B)) p) ≤ lowU C B p ∧
    arrayNorm (time C (curlError C B) p) ≤ lowU C B p ∧
    arrayNorm (grad C (curlError C B) p) ≤ lowU C B p := by
  have h₁ := arrayNorm_nonneg (curvatureField C p)
  have h₂ := arrayNorm_nonneg (grad C (spatialField C) p)
  have h₃ := arrayNorm_nonneg (time C (spatialField C) p)
  have h₄ := arrayNorm_nonneg (jet C 2 (matrices B) p)
  have h₅ := arrayNorm_nonneg (grad C (time C (matrices B)) p)
  have h₆ := arrayNorm_nonneg (time C (curlError C B) p)
  have h₇ := arrayNorm_nonneg (grad C (curlError C B) p)
  unfold lowU
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem fluxSize_nonneg : 0 ≤ fluxSize C B p := mul_nonneg lowX_nonneg le_U.1

/-- The four products are bounded by the size of the source. -/
theorem le_source : lowU C B p * lowU C B p ≤ sourceSize C B p ∧
    lowX C B p * lowY C B p * lowU C B p ≤ sourceSize C B p ∧
    lowX C B p * lowX C B p * (lowY C B p * lowY C B p) ≤ sourceSize C B p ∧
    lowX C B p * lowY C B p * lowU C B p + arrayNorm (spatialField C p) *
      arrayNorm (grad C (temporalField C) p) * lowY C B p ≤ sourceSize C B p := by
  have hx := lowX_nonneg (C := C) (B := B) (p := p)
  have hy := lowY_nonneg (C := C) (B := B) (p := p)
  have hu := (le_U (C := C) (B := B) (p := p)).1
  have h₁ : 0 ≤ lowU C B p ^ 2 := sq_nonneg _
  have h₂ := mul_nonneg (mul_nonneg hx hy) hu
  have h₃ := mul_nonneg (sq_nonneg (lowX C B p)) (sq_nonneg (lowY C B p))
  have h₄ := mul_nonneg (mul_nonneg (arrayNorm_nonneg (spatialField C p))
    (arrayNorm_nonneg (grad C (temporalField C) p))) hy
  unfold sourceSize
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

end Sizes

/-! ### The kinds of products -/

namespace Splits

variable {C : Setting I g t} {B : Fin 3 → M → Mat} {κ₁ κ₂ κ₃ κ₄ : Type*} [Fintype κ₁] [Fintype κ₂]
  [Fintype κ₃] [Fintype κ₄] {P : M → κ₁ → ℝ} {Q : M → κ₂ → ℝ} {R : M → κ₃ → ℝ} {S : M → κ₄ → ℝ}
  (hP : SmoothArray I P) (hQ : SmoothArray I Q)
include hP hQ

/-- `UU` -/
theorem UU (h₁ : ∀ p, arrayNorm (P p) ≤ lowU C B p) (h₂ : ∀ p, arrayNorm (Q p) ≤ lowU C B p) :
    Splits C (fluxSize C B) (sourceSize C B) 1 (tensorField P Q) :=
  .plain (hP.tensor hQ) (fun _ => fluxSize_nonneg) fun p => (tensor_length P Q p).trans_le
    ((mul_le_mul (h₁ p) (h₂ p) (arrayNorm_nonneg _) le_U.1).trans le_source.1)

/-- `(dQ)P` with `P` of the type `X` -/
theorem UX (h₁ : ∀ p, arrayNorm (P p) ≤ lowX C B p) (h₂ : ∀ p, arrayNorm (grad C P p) ≤ lowU C B p)
    (h₃ : ∀ p, arrayNorm (Q p) ≤ lowU C B p) :
    Splits C (fluxSize C B) (sourceSize C B) (productBound κ₂ κ₁) (tensorField (grad C Q) P) := by
  refine product hQ hP (fun p => ?_) (fun p => ?_) fun p => ?_
  · exact (mul_comm _ _).trans_le (mul_le_mul (h₁ p) (h₃ p) (arrayNorm_nonneg _) lowX_nonneg)
  · refine le_trans ?_ le_source.2.1
    rw [mul_comm (arrayNorm (Q p)),← mul_assoc]
    exact mul_le_mul (mul_le_mul A_le ((h₁ p).trans X_le) (arrayNorm_nonneg _) lowX_nonneg) (h₃ p)
      (arrayNorm_nonneg _) (mul_nonneg lowX_nonneg lowY_nonneg)
  · exact (mul_le_mul (h₃ p) (h₂ p) (arrayNorm_nonneg _) le_U.1).trans le_source.1

/-- `P dQ` with `P` of the type `X` -/
theorem XU (h₁ : ∀ p, arrayNorm (P p) ≤ lowX C B p) (h₂ : ∀ p, arrayNorm (grad C P p) ≤ lowU C B p)
    (h₃ : ∀ p, arrayNorm (Q p) ≤ lowU C B p) :
    Splits C (fluxSize C B) (sourceSize C B) (rightBound κ₁ κ₂) (tensorField P (grad C Q)) := by
  refine product_right hP hQ (fun p => ?_) (fun p => ?_) fun p => ?_
  · exact mul_le_mul (h₁ p) (h₃ p) (arrayNorm_nonneg _) lowX_nonneg
  · refine le_trans ?_ le_source.2.1
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul A_le ((h₁ p).trans X_le) (arrayNorm_nonneg _) lowX_nonneg) (h₃ p)
      (arrayNorm_nonneg _) (mul_nonneg lowX_nonneg lowY_nonneg)
  · exact (mul_le_mul (h₂ p) (h₃ p) (arrayNorm_nonneg _) le_U.1).trans le_source.1

/-- `P d²Q` with `P` of the type `X` -/
theorem XJ (h₁ : ∀ p, arrayNorm (P p) ≤ lowX C B p) (h₂ : ∀ p, arrayNorm (grad C P p) ≤ lowU C B p)
    (h₃ : ∀ p, arrayNorm (grad C Q p) ≤ lowU C B p) :
    Splits C (fluxSize C B) (sourceSize C B) (jetBound κ₁ κ₂) (tensorField P (jet C 2 Q)) := by
  refine product_jet hP hQ (fun p => ?_) (fun p => ?_) fun p => ?_
  · exact mul_le_mul (h₁ p) (h₃ p) (arrayNorm_nonneg _) lowX_nonneg
  · refine le_trans ?_ le_source.2.1
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul A_le ((h₁ p).trans X_le) (arrayNorm_nonneg _) lowX_nonneg) (h₃ p)
      (arrayNorm_nonneg _) (mul_nonneg lowX_nonneg lowY_nonneg)
  · exact (mul_le_mul (h₂ p) (h₃ p) (arrayNorm_nonneg _) le_U.1).trans le_source.1

variable (hR : SmoothArray I R)
include hR

theorem XYU (h₁ : ∀ p, arrayNorm (P p) ≤ lowX C B p) (h₂ : ∀ p, arrayNorm (Q p) ≤ lowY C B p)
    (h₃ : ∀ p, arrayNorm (R p) ≤ lowU C B p) :
    Splits C (fluxSize C B) (sourceSize C B) 1 (tensorField P (tensorField Q R)) := by
  refine .plain (hP.tensor (hQ.tensor hR)) (fun _ => fluxSize_nonneg) fun p => ?_
  rw [tensor_length,tensor_length,← mul_assoc]
  exact (mul_le_mul (mul_le_mul (h₁ p) (h₂ p) (arrayNorm_nonneg _) lowX_nonneg) (h₃ p)
    (arrayNorm_nonneg _) (mul_nonneg lowX_nonneg lowY_nonneg)).trans le_source.2.1

theorem XUY (h₁ : ∀ p, arrayNorm (P p) ≤ lowX C B p) (h₂ : ∀ p, arrayNorm (Q p) ≤ lowU C B p)
    (h₃ : ∀ p, arrayNorm (R p) ≤ lowY C B p) :
    Splits C (fluxSize C B) (sourceSize C B) 1 (tensorField P (tensorField Q R)) := by
  refine .plain (hP.tensor (hQ.tensor hR)) (fun _ => fluxSize_nonneg) fun p => ?_
  rw [tensor_length,tensor_length,mul_comm (arrayNorm (Q p)),← mul_assoc]
  exact (mul_le_mul (mul_le_mul (h₁ p) (h₃ p) (arrayNorm_nonneg _) lowX_nonneg) (h₂ p)
    (arrayNorm_nonneg _) (mul_nonneg lowX_nonneg lowY_nonneg)).trans le_source.2.1

theorem YUX (h₁ : ∀ p, arrayNorm (P p) ≤ lowY C B p) (h₂ : ∀ p, arrayNorm (Q p) ≤ lowU C B p)
    (h₃ : ∀ p, arrayNorm (R p) ≤ lowX C B p) :
    Splits C (fluxSize C B) (sourceSize C B) 1 (tensorField P (tensorField Q R)) := by
  refine .plain (hP.tensor (hQ.tensor hR)) (fun _ => fluxSize_nonneg) fun p => ?_
  have he : arrayNorm (P p) * (arrayNorm (Q p) * arrayNorm (R p)) =
      arrayNorm (R p) * arrayNorm (P p) * arrayNorm (Q p) := by ring
  rw [tensor_length,tensor_length,he]
  exact (mul_le_mul (mul_le_mul (h₃ p) (h₁ p) (arrayNorm_nonneg _) lowX_nonneg) (h₂ p)
    (arrayNorm_nonneg _) (mul_nonneg lowX_nonneg lowY_nonneg)).trans le_source.2.1

theorem XXU (h₁ : ∀ p, arrayNorm (P p) ≤ lowX C B p) (h₂ : ∀ p, arrayNorm (Q p) ≤ lowX C B p)
    (h₃ : ∀ p, arrayNorm (R p) ≤ lowU C B p) :
    Splits C (fluxSize C B) (sourceSize C B) 1 (tensorField (tensorField P Q) R) := by
  refine .plain ((hP.tensor hQ).tensor hR) (fun _ => fluxSize_nonneg) fun p => ?_
  rw [tensor_length,tensor_length]
  exact (mul_le_mul (mul_le_mul (h₁ p) ((h₂ p).trans X_le) (arrayNorm_nonneg _) lowX_nonneg) (h₃ p)
    (arrayNorm_nonneg _) (mul_nonneg lowX_nonneg lowY_nonneg)).trans le_source.2.1

variable (hS : SmoothArray I S)
include hS

theorem XXYY (h₁ : ∀ p, arrayNorm (P p) ≤ lowX C B p) (h₂ : ∀ p, arrayNorm (Q p) ≤ lowX C B p)
    (h₃ : ∀ p, arrayNorm (R p) ≤ lowY C B p) (h₄ : ∀ p, arrayNorm (S p) ≤ lowY C B p) :
    Splits C (fluxSize C B) (sourceSize C B) 1
        (tensorField P (tensorField Q (tensorField R S))) ∧
      Splits C (fluxSize C B) (sourceSize C B) 1
        (tensorField (tensorField P Q) (tensorField R S)) := by
  have h (p : M) : arrayNorm (P p) * arrayNorm (Q p) * (arrayNorm (R p) * arrayNorm (S p)) ≤
      sourceSize C B p :=
    (mul_le_mul (mul_le_mul (h₁ p) (h₂ p) (arrayNorm_nonneg _) lowX_nonneg)
      (mul_le_mul (h₃ p) (h₄ p) (arrayNorm_nonneg _) lowY_nonneg)
        (mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))
          (mul_nonneg lowX_nonneg lowX_nonneg)).trans le_source.2.2.1
  refine ⟨.plain (hP.tensor (hQ.tensor (hR.tensor hS))) (fun _ => fluxSize_nonneg) fun p => ?_,
    .plain ((hP.tensor hQ).tensor (hR.tensor hS)) (fun _ => fluxSize_nonneg) fun p => ?_⟩
  · rw [tensor_length,tensor_length,tensor_length,← mul_assoc]
    exact h p
  · rw [tensor_length,tensor_length,tensor_length]
    exact h p

end Splits

end Curvature.Cartan.Remainder
