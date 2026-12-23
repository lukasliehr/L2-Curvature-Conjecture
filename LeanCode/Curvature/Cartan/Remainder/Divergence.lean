import Curvature.Cartan.Remainder.Components
import Curvature.Recovery.Remainder.Source

/-!
# Products with one spatial derivative in divergence form

For step 2 of `st:a20-cartan-remainder:window`. An array `S` splits at the sizes `(m,n)` if
`S = div F + G` entry by entry, with smooth arrays, `|F| ≤ c m` and `|G| ≤ c n`. Here `div F` is the
divergence of a spatial one-form in the frame, which contains the trace of the rotation
coefficients. This property is stable under joins and constant linear maps. The product rule moves
a spatial derivative from one factor of a product to the other one. For the acceleration the
divergence is known from the lapse equation.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cartan.Remainder

open Connection (Setting der_mul ev smoothAlgebra)
open DivCurl (arrayNorm arrayNorm_add arrayNorm_nonneg arrayNorm_reindex arrayNorm_sq)
open Recovery

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-! ### The product rule and the divergence -/

section Rules

variable (C : Setting I g t) {κ κ' : Type*}

/-- The product rule for a spatial frame derivative. -/
theorem space_product {u v : M → ℝ} (hu : SmoothScalar I u) (hv : SmoothScalar I v) (p : M)
    (i : Fin 3) : C.d (fun q => u q * v q) p i = C.d u p i * v p + u p * C.d v p i := by
  have h := congrArg (ev I p)
    (der_mul (C.algebra.d i) (⟨u,hu⟩ : smoothAlgebra I M) ⟨v,hv⟩)
  exact h.trans ((map_add (ev I p) _ _).trans
    (congrArg₂ (· + ·) (map_mul (ev I p) _ _) (map_mul (ev I p) _ _)))

theorem space_zero (p : M) (i : Fin 3) : C.d (fun _ => (0:ℝ)) p i = 0 := by
  have h := C.ev_d p i (0 : smoothAlgebra I M)
  rw [map_zero,map_zero] at h
  exact h.symm

/-- The divergence of the acceleration, by the lapse equation. -/
theorem acceleration_divergence (hv : C.metric.Vacuum) (p : M) :
    ∑ i, (C.d (C.a i) p i + C.a i p ^ 2 - C.beta i p * C.a i p) = C.normSqK p := by
  have hl : C.algebra.lap (C.algebra.n : smoothAlgebra I M) = C.algebra.n * C.algebra.kk :=
    Connection.ev_ext fun q => by
      rw [C.ev_lap,map_mul,C.ev_kk]
      exact C.laplacian_lapse_vacuum hv q
  have h := congrArg (ev I p) (Connection.FrameAlgebra.accel_trace hl)
  have ha (i : Fin 3) : ev I p (C.algebra.d i (C.algebra.a i)) = C.d (C.a i) p i :=
    congrArg (fun f => C.d f p i) (funext fun q => C.ev_a q i)
  simp only [map_sum,map_add,map_sub,map_mul,map_pow,ha,C.ev_a,C.ev_β,C.ev_kk] at h
  exact h

/-- The divergence of a family of spatial one-forms, entry by entry. -/
def divArray (F : M → Fin 3 × κ → ℝ) (p : M) (b : κ) : ℝ := C.divSpace (fun i q => F q (i,b)) p

variable [Fintype κ]

/-- A constant linear map commutes with the divergence. -/
theorem divArray_linear (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) {F : M → Fin 3 × κ → ℝ}
    (hF : SmoothArray I F) (p : M) :
    divArray C (fun q a => Φ (fun b => F q (a.1,b)) a.2) p = Φ (divArray C F p) := by
  have he : divArray C F p = ∑ i, (fun b => grad C (fun q b => F q (i,b)) p (i,b)) -
      ∑ l, C.beta l p • fun b => F p (l,b) := by
    funext b
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  have hk (i : Fin 3) : Φ (fun b => grad C (fun q b => F q (i,b)) p (i,b)) =
      fun b => grad C (fun q => Φ fun b => F q (i,b)) p (i,b) :=
    (words_linear C (fun i : Fin 3 => [i.succ]) Φ (U := fun q b => F q (i,b))
      (fun b => hF (i,b)) p i).symm
  rw [he,map_sub,map_sum,map_sum]
  simp only [map_smul,hk]
  funext b
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

end Rules

/-! ### Arrays in divergence form -/

/-- `S = div F + G` with smooth arrays and the bounds `|F| ≤ c m` and `|G| ≤ c n` at every
point. -/
def Splits (C : Setting I g t) (m n : M → ℝ) (c : ℝ) {κ : Type*} [Fintype κ]
    (S : M → κ → ℝ) : Prop :=
  ∃ (F : M → Fin 3 × κ → ℝ) (G : M → κ → ℝ), SmoothArray I F ∧ SmoothArray I G ∧
    (∀ p, S p = divArray C F p + G p) ∧ (∀ p, arrayNorm (F p) ≤ c * m p) ∧
      ∀ p, arrayNorm (G p) ≤ c * n p

/-- The one-form `δ_ij U_a V_b` with the divergence `d_i(U_a V_b) - β_i U_a V_b`. -/
def fluxMap (κ κ' : Type*) : (κ × κ' → ℝ) →ₗ[ℝ] Fin 3 × (Fin 3 × κ) × κ' → ℝ where
  toFun v a := if a.1 = a.2.1.1 then v (a.2.1.2,a.2.2) else 0
  map_add' v w := funext fun a => by
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := funext fun a => by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> simp

/-- The products `β_i U_a V_b`, where `β_i` is a sum of entries of `A`. -/
def traceMap (κ κ' : Type*) :
    ((Fin 3 × Fin 4 × Fin 4) × κ × κ' → ℝ) →ₗ[ℝ] (Fin 3 × κ) × κ' → ℝ :=
  gather fun (l : Fin 3) (a : (Fin 3 × κ) × κ') => ((l,a.1.1.succ,l.succ),(a.1.2,a.2))

/-- The products `U_a d_iV_b`. -/
def shiftMap (κ κ' : Type*) : (κ × Fin 3 × κ' → ℝ) →ₗ[ℝ] (Fin 3 × κ) × κ' → ℝ :=
  LinearMap.funLeft ℝ ℝ fun a => (a.1.2,(a.1.1,a.2))

section Bounds

variable (κ κ' : Type*) [Fintype κ] [Fintype κ']

/-- The constant of the product rule. -/
def productBound : ℝ :=
  linearBound (fluxMap κ κ') + (linearBound (traceMap κ κ') + linearBound (shiftMap κ κ'))

/-- The constant of the product rule with the derivative on the second factor. -/
def rightBound : ℝ := linearBound (LinearMap.funLeft ℝ ℝ Prod.swap :
  ((Fin 3 × κ') × κ → ℝ) →ₗ[ℝ] κ × Fin 3 × κ' → ℝ) * productBound κ' κ

/-- The position of the entry `d_i d_j V_b` of the second jet. -/
def jetIndex (κ κ' : Type*) (a : κ × (Fin 2 → Fin 3) × κ') : κ × Fin 3 × Fin 3 × κ' :=
  (a.1,(a.2.1 0,(a.2.1 1,a.2.2)))

/-- The constant of the product rule with two derivatives on the second factor. -/
def jetBound : ℝ :=
  linearBound (LinearMap.funLeft ℝ ℝ (jetIndex κ κ')) * rightBound κ (Fin 3 × κ')

end Bounds

namespace Splits

variable {C : Setting I g t} {m n : M → ℝ} {c c' : ℝ} {κ κ' : Type*} [Fintype κ] [Fintype κ']
  {S : M → κ → ℝ} {S' : M → κ' → ℝ} {U : M → κ → ℝ} {V : M → κ' → ℝ}

theorem mono (h : Splits C m n c S) (hc : c ≤ c') (hm : ∀ p, 0 ≤ m p) (hn : ∀ p, 0 ≤ n p) :
    Splits C m n c' S := by
  obtain ⟨F,G,hF,hG,he,h₁,h₂⟩ := h
  exact ⟨F,G,hF,hG,he,fun p => (h₁ p).trans (mul_le_mul_of_nonneg_right hc (hm p)),
    fun p => (h₂ p).trans (mul_le_mul_of_nonneg_right hc (hn p))⟩

/-- An array without a divergence part. -/
theorem plain (hS : SmoothArray I S) (hm : ∀ p, 0 ≤ m p) (h : ∀ p, arrayNorm (S p) ≤ n p) :
    Splits C m n 1 S := by
  refine ⟨fun _ _ => 0,S,fun _ => .constant 0,hS,fun p => ?_,fun p => ?_,fun p =>
    (h p).trans_eq (one_mul _).symm⟩
  · funext b
    have hz : divArray C (fun (_ : M) (_ : Fin 3 × κ) => (0:ℝ)) p b = 0 := by
      simp only [divArray,Connection.Setting.divSpace,space_zero,mul_zero,Finset.sum_const_zero,
        sub_zero]
    rw [Pi.add_apply,hz,zero_add]
  · rw [one_mul]
    refine le_of_eq_of_le ?_ (hm p)
    simp [arrayNorm]

theorem joined (h : Splits C m n c S) (h' : Splits C m n c' S') :
    Splits C m n (c + c') (joined S S') := by
  obtain ⟨F,G,hF,hG,he,h₁,h₂⟩ := h
  obtain ⟨F',G',hF',hG',he',h₁',h₂'⟩ := h'
  refine ⟨fun p => Recovery.joined F F' p ∘ Equiv.prodSumDistrib (Fin 3) κ κ',
    Recovery.joined G G',fun a => (hF.joined hF') _,hG.joined hG',fun p => ?_,fun p => ?_,
      fun p => ?_⟩
  · funext b
    rcases b with b | b
    · exact congrFun (he p) b
    · exact congrFun (he' p) b
  · rw [arrayNorm_reindex,add_mul]
    exact (joined_length F F' p).trans (add_le_add (h₁ p) (h₁' p))
  · rw [add_mul]
    exact (joined_length G G' p).trans (add_le_add (h₂ p) (h₂' p))

theorem linear (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) (h : Splits C m n c S) :
    Splits C m n (linearBound Φ * c) fun p => Φ (S p) := by
  obtain ⟨F,G,hF,hG,he,h₁,h₂⟩ := h
  refine ⟨fun q a => Φ (fun b => F q (a.1,b)) a.2,fun q => Φ (G q),fun a =>
    linear_smooth Φ (U := fun q b => F q (a.1,b)) (fun b => hF (a.1,b)) a.2,
      linear_smooth Φ hG,fun p => ?_,fun p => ?_,fun p => ?_⟩
  · rw [divArray_linear C Φ hF p,← map_add,← he p]
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₁ p) (linearBound_nonneg Φ))
    refine le_of_sq_le_sq ?_ (mul_nonneg (linearBound_nonneg Φ) (arrayNorm_nonneg _))
    rw [mul_pow,arrayNorm_sq,arrayNorm_sq,Fintype.sum_prod_type,Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := pow_le_pow_left₀ (arrayNorm_nonneg _) (linearBound_le Φ fun b => F p (i,b)) 2
    rwa [mul_pow,arrayNorm_sq,arrayNorm_sq] at hi
  · rw [mul_assoc]
    exact (linearBound_le Φ _).trans (mul_le_mul_of_nonneg_left (h₂ p) (linearBound_nonneg Φ))

theorem add {S' : M → κ → ℝ} (h : Splits C m n c S) (h' : Splits C m n c' S') :
    Splits C m n (linearBound (LinearMap.funLeft ℝ ℝ Sum.inl +
      LinearMap.funLeft ℝ ℝ Sum.inr : (κ ⊕ κ → ℝ) →ₗ[ℝ] κ → ℝ) * (c + c')) fun p => S p + S' p :=
  (h.joined h').linear _

/-- The product rule `(d_iU) V = d_i(U V) - U d_iV` in divergence form. -/
theorem product (hU : SmoothArray I U) (hV : SmoothArray I V)
    (h₁ : ∀ p, arrayNorm (U p) * arrayNorm (V p) ≤ m p)
    (h₂ : ∀ p, arrayNorm (spatialField C p) * (arrayNorm (U p) * arrayNorm (V p)) ≤ n p)
    (h₃ : ∀ p, arrayNorm (U p) * arrayNorm (grad C V p) ≤ n p) :
    Splits C m n (productBound κ κ') (tensorField (grad C U) V) := by
  have hA := (fields_smooth C).1
  have hm (p : M) : 0 ≤ m p :=
    (mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _)).trans (h₁ p)
  have hn (p : M) : 0 ≤ n p :=
    (mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _)).trans (h₃ p)
  have b₁ := linearBound_nonneg (fluxMap κ κ')
  have b₂ := linearBound_nonneg (traceMap κ κ')
  have b₃ := linearBound_nonneg (shiftMap κ κ')
  refine ⟨fun p => fluxMap κ κ' (tensorField U V p),fun p =>
    traceMap κ κ' (tensorField (spatialField C) (tensorField U V) p) -
      shiftMap κ κ' (tensorField U (grad C V) p),linear_smooth _ (hU.tensor hV),fun b =>
        (linear_smooth (traceMap κ κ') (hA.tensor (hU.tensor hV)) b).sub
          (linear_smooth (shiftMap κ κ') (hU.tensor hV.grad) b),fun p => ?_,fun p => ?_,
            fun p => ?_⟩
  · funext ⟨⟨i,a⟩,b⟩
    have hd (j : Fin 3) : C.d (fun q => fluxMap κ κ' (tensorField U V q) (j,((i,a),b))) p j =
        if j = i then grad C U p (i,a) * V p b + U p a * grad C V p (i,b) else 0 := by
      split_ifs with h
      · subst h
        have he : (fun q => fluxMap κ κ' (tensorField U V q) (j,((j,a),b))) =
            fun q => U q a * V q b := funext fun q => if_pos rfl
        rw [he,space_product C (hU a) (hV b)]
        rfl
      · have he : (fun q => fluxMap κ κ' (tensorField U V q) (j,((i,a),b))) = fun _ => 0 :=
          funext fun q => if_neg h
        rw [he,space_zero]
    have hf (l : Fin 3) : fluxMap κ κ' (tensorField U V p) (l,((i,a),b)) =
        if l = i then U p a * V p b else 0 := rfl
    have ht : traceMap κ κ' (tensorField (spatialField C) (tensorField U V) p) ((i,a),b) =
        C.beta i p * (U p a * V p b) := by
      rw [traceMap,gather_apply,Connection.Setting.beta,Finset.sum_mul]
      rfl
    have hs : shiftMap κ κ' (tensorField U (grad C V) p) ((i,a),b) =
        U p a * grad C V p (i,b) := rfl
    change grad C U p (i,a) * V p b = divArray C _ p ((i,a),b) + (traceMap κ κ' _ ((i,a),b) -
      shiftMap κ κ' _ ((i,a),b))
    rw [ht,hs,divArray,Connection.Setting.divSpace]
    simp only [hd,hf,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring
  · refine (linearBound_le _ _).trans ?_
    rw [tensor_length]
    refine (mul_le_mul_of_nonneg_left (h₁ p) b₁).trans (mul_le_mul_of_nonneg_right ?_ (hm p))
    exact le_add_of_nonneg_right (add_nonneg b₂ b₃)
  · have ht := (linearBound_le (traceMap κ κ')
      (tensorField (spatialField C) (tensorField U V) p)).trans (mul_le_mul_of_nonneg_left
        ((tensor_length _ _ p).trans (congrArg _ (tensor_length U V p)) |>.trans_le (h₂ p)) b₂)
    have hs := (linearBound_le (shiftMap κ κ') (tensorField U (grad C V) p)).trans
      (mul_le_mul_of_nonneg_left ((tensor_length _ _ p).trans_le (h₃ p)) b₃)
    refine (length_sub _ _).trans ((add_le_add ht hs).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left b₁) (hn p)

/-- The product rule with the derivative on the second factor. -/
theorem product_right (hU : SmoothArray I U) (hV : SmoothArray I V)
    (h₁ : ∀ p, arrayNorm (U p) * arrayNorm (V p) ≤ m p)
    (h₂ : ∀ p, arrayNorm (spatialField C p) * (arrayNorm (U p) * arrayNorm (V p)) ≤ n p)
    (h₃ : ∀ p, arrayNorm (grad C U p) * arrayNorm (V p) ≤ n p) :
    Splits C m n (rightBound κ κ') (tensorField U (grad C V)) := by
  have h := (product (C := C) (m := m) (n := n) hV hU (fun p => (mul_comm _ _).trans_le (h₁ p))
    (fun p => (congrArg _ (mul_comm _ _)).trans_le (h₂ p))
      fun p => (mul_comm _ _).trans_le (h₃ p)).linear
        (LinearMap.funLeft ℝ ℝ Prod.swap : _ →ₗ[ℝ] κ × Fin 3 × κ' → ℝ)
  have he : tensorField U (grad C V) = fun p => (LinearMap.funLeft ℝ ℝ Prod.swap :
      ((Fin 3 × κ') × κ → ℝ) →ₗ[ℝ] κ × Fin 3 × κ' → ℝ) (tensorField (grad C V) U p) :=
    funext fun p => funext fun a => mul_comm _ _
  rwa [he,rightBound]

/-- The product rule for the second derivatives of the second factor. -/
theorem product_jet (hU : SmoothArray I U) (hV : SmoothArray I V)
    (h₁ : ∀ p, arrayNorm (U p) * arrayNorm (grad C V p) ≤ m p)
    (h₂ : ∀ p, arrayNorm (spatialField C p) * (arrayNorm (U p) * arrayNorm (grad C V p)) ≤ n p)
    (h₃ : ∀ p, arrayNorm (grad C U p) * arrayNorm (grad C V p) ≤ n p) :
    Splits C m n (jetBound κ κ') (tensorField U (jet C 2 V)) := by
  have h := (product_right (C := C) hU hV.grad h₁ h₂ h₃).linear
    (LinearMap.funLeft ℝ ℝ (jetIndex κ κ'))
  have he : tensorField U (jet C 2 V) = fun p => LinearMap.funLeft ℝ ℝ (jetIndex κ κ')
      (tensorField U (grad C (grad C V)) p) := funext fun p => funext fun ⟨a,w,b⟩ =>
    congrArg (U p a * ·) (TimeSource.jet_second C V p w b)
  rwa [he,jetBound]

/-- The term `∑ a_i d_iV`. Its divergence part is `a_i V` and `div a = |k|² - |a|²`. -/
theorem acceleration (hv : C.metric.Vacuum) (hU : SmoothArray I U)
    (h₁ : ∀ p, arrayNorm (accelerationField C p) * arrayNorm (U p) ≤ m p)
    (h₂ : ∀ p, (arrayNorm (secondField C p) ^ 2 + arrayNorm (accelerationField C p) ^ 2) *
      arrayNorm (U p) ≤ n p) :
    Splits C m n 1 fun p b => ∑ i, C.a i p * grad C U p (i,b) := by
  have ha := (fields_smooth C).2.2.2.2.1
  have hK (p : M) : C.normSqK p = arrayNorm (secondField C p) ^ 2 := by
    rw [arrayNorm_sq,Fintype.sum_prod_type]
    rfl
  have hA (p : M) : ∑ i, C.a i p ^ 2 = arrayNorm (accelerationField C p) ^ 2 :=
    (arrayNorm_sq _).symm
  refine ⟨tensorField (accelerationField C) U,fun p b =>
    (∑ i, C.a i p ^ 2 - C.normSqK p) * U p b,ha.tensor hU,fun b =>
      ((SmoothScalar.sum _ fun i => ?_).sub C.smooth_normSqK).mul (hU b),fun p => ?_,fun p => ?_,
        fun p => ?_⟩
  · simpa only [sq] using (C.smooth_a i).mul (C.smooth_a i)
  · funext b
    have hd (i : Fin 3) : C.d (fun q => tensorField (accelerationField C) U q (i,b)) p i =
        C.d (C.a i) p i * U p b + C.a i p * grad C U p (i,b) :=
      space_product C (C.smooth_a i) (hU b) p i
    have hs := acceleration_divergence C hv p
    change _ = ∑ i, C.d (fun q => tensorField (accelerationField C) U q (i,b)) p i -
      ∑ l, C.beta l p * (C.a l p * U p b) + (∑ i, C.a i p ^ 2 - C.normSqK p) * U p b
    rw [← hs]
    simp only [hd]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
    ring
  · rw [one_mul,tensor_length]
    exact h₁ p
  · rw [one_mul]
    refine le_trans ?_ (h₂ p)
    refine le_of_sq_le_sq ?_ (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (arrayNorm_nonneg _))
    rw [arrayNorm_sq,mul_pow,arrayNorm_sq (U p),Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_pow,hK,hA]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine sq_le_sq' ?_ ?_ <;> nlinarith [sq_nonneg (arrayNorm (secondField C p)),
      sq_nonneg (arrayNorm (accelerationField C p))]

end Splits

end Curvature.Cartan.Remainder
