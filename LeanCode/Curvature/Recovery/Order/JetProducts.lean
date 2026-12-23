import Curvature.Recovery.Order.ProductLists
import Curvature.Recovery.CapSetting
import Curvature.Recovery.CurvatureEvolution
import Curvature.Recovery.ReducedArrays
import Curvature.Strategy.Schematic

/-!
# Jets of linear images and of products of arrays

The ordered derivatives of a fixed linear image of an array are the linear images of the ordered
derivatives. For the array of all products of the entries of two arrays the ordered Leibniz rule
gives a sum over the pairs of orders with the given total. All constants depend only on the order
and the index sets. A fixed list of products of the entries of given arrays is a linear image of
such a product array, and the linear map contains its coefficients.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Connection.Words (composite part part_length)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open LapseWords (dW)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {κ κ' κ'' : Type*} [Fintype κ] [Fintype κ'] [Fintype κ'']
  {U : M → κ → ℝ} {V : M → κ' → ℝ} {Z : M → κ'' → ℝ}

/-! ### Linear images -/

omit [Fintype κ'] in
theorem linear_entry (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) : ∃ c : κ' → κ → ℝ, ∀ v b,
    Φ v b = ∑ i, c b i * v i := by
  classical
  refine ⟨fun b i => Φ (fun k => if i = k then 1 else 0) b,fun v b => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ Φ v,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem smooth_multiple (c : ℝ) {f : M → ℝ} (hf : SmoothScalar I f) :
    SmoothScalar I fun p => c * f p := (SmoothScalar.constant c).mul hf

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [Fintype κ'] in
theorem linear_smooth (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) (hU : SmoothArray I U) :
    SmoothArray I fun p => Φ (U p) := by
  obtain ⟨c,hc⟩ := linear_entry Φ
  intro b
  simp only [hc]
  exact .sum _ fun i => smooth_multiple (c b i) (hU i)

omit [Fintype κ'] in
theorem words_linear {β : Type*} (W : β → List (Fin 4)) (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ)
    (hU : SmoothArray I U) (p : M) (w : β) :
    (fun b => words C W (fun q => Φ (U q)) p (w,b)) = Φ fun b => words C W U p (w,b) := by
  obtain ⟨c,hc⟩ := linear_entry Φ
  funext b
  rw [hc]
  simp only [words,hc]
  refine (composite_sum (e := C.e) C.smooth (W w) Finset.univ
    (f := fun i q => c b i * U q i) (fun i => smooth_multiple (c b i) (hU i)) p).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    composite_const_mul (e := C.e) C.smooth (W w) (c b i) (hU i) p

/-- A bound for a linear map in the Euclidean lengths. -/
def linearBound (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) : ℝ := (linear_length Φ).choose

theorem linearBound_nonneg (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) : 0 ≤ linearBound Φ :=
  (linear_length Φ).choose_spec.1

theorem linearBound_le (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) (v : κ → ℝ) :
    arrayNorm (Φ v) ≤ linearBound Φ * arrayNorm v := (linear_length Φ).choose_spec.2 v

/-- The jets of a linear image. The constant depends only on the linear map. -/
theorem words_linear_le {β : Type*} [Fintype β] (W : β → List (Fin 4))
    (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) (hU : SmoothArray I U) (p : M) :
    arrayNorm (words C W (fun q => Φ (U q)) p) ≤ linearBound Φ * arrayNorm (words C W U p) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (linearBound_nonneg Φ) (arrayNorm_nonneg _))
  rw [mul_pow,arrayNorm_sq,arrayNorm_sq,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hw := linearBound_le Φ fun b => words C W U p (w,b)
  rw [← words_linear C W Φ hU p w] at hw
  have hs := pow_le_pow_left₀ (arrayNorm_nonneg _) hw 2
  rwa [mul_pow,arrayNorm_sq,arrayNorm_sq] at hs

/-! ### Products -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [Fintype κ] [Fintype κ'] in
theorem SmoothArray.tensor (hU : SmoothArray I U) (hV : SmoothArray I V) :
    SmoothArray I (tensorField U V) := fun a => (hU a.1).mul (hV a.2)

/-- An ordered derivative of an entry is an entry of a jet. -/
theorem word_le_jet (W : List (Fin 3)) (U : M → κ → ℝ) (p : M) (b : κ) :
    |dW C W (fun q => U q b) p| ≤ arrayNorm (jet C W.length U p) := by
  have h : jet C W.length U p (W.get,b) = dW C W (fun q => U q b) p := by
    rw [jet_apply,List.ofFn_get]
  rw [← h]
  refine abs_le_of_sq_le_sq ?_ (arrayNorm_nonneg _)
  rw [arrayNorm_sq]
  exact Finset.single_le_sum (f := fun a => jet C W.length U p a ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ _)

/-- The product of the lengths of two jets. -/
def jetPair (U : M → κ → ℝ) (V : M → κ' → ℝ) (p : M) (e : ℕ × ℕ) : ℝ :=
  arrayNorm (jet C e.1 U p) * arrayNorm (jet C e.2 V p)

theorem jetPair_nonneg (U : M → κ → ℝ) (V : M → κ' → ℝ) (p : M) (e : ℕ × ℕ) :
    0 ≤ jetPair C U V p e := mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _)

/-- The sum of the products of lengths with the total order `r`. -/
def leibniz (r : ℕ) (U : M → κ → ℝ) (V : M → κ' → ℝ) (p : M) : ℝ :=
  ∑ e ∈ Finset.antidiagonal r, jetPair C U V p e

theorem jetPair_le {r : ℕ} {e : ℕ × ℕ} (he : e.1 + e.2 = r) (U : M → κ → ℝ) (V : M → κ' → ℝ)
    (p : M) : jetPair C U V p e ≤ leibniz C r U V p :=
  Finset.single_le_sum (f := jetPair C U V p) (fun e _ => jetPair_nonneg C U V p e)
    (Finset.mem_antidiagonal.mpr he)

/-- The ordered Leibniz rule for one word and one pair of entries. -/
theorem word_product_le (hU : SmoothArray I U) (hV : SmoothArray I V) (W : List (Fin 3)) (p : M)
    (b : κ) (b' : κ') : |dW C W (fun q => U q b * V q b') p| ≤
      (2 ^ W.length : ℕ) * leibniz C W.length U V p := by
  rw [dW_mul C W (hU b) (hV b')]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
    leibniz C W.length U V p) fun σ _ => ?_).trans_eq ?_)
  · have h₁ := word_le_jet C (part W σ 0) U p b
    have h₂ := word_le_jet C (part W σ 1) V p b'
    have hl := part_length W σ
    rw [Fin.sum_univ_two] at hl
    rw [abs_mul]
    exact (mul_le_mul h₁ h₂ (abs_nonneg _) (arrayNorm_nonneg _)).trans
      (jetPair_le C (e := ((part W σ 0).length,(part W σ 1).length)) hl U V p)
  · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin]

/-- The ordered Leibniz rule for the product array. -/
theorem jet_tensor (hU : SmoothArray I U) (hV : SmoothArray I V) (r : ℕ) (p : M) :
    arrayNorm (jet C r (tensorField U V) p) ≤
      (3 ^ r * (Fintype.card κ * Fintype.card κ') * 2 ^ r : ℕ) * leibniz C r U V p := by
  refine (Strategy.norm_le_sum _).trans ((Finset.sum_le_sum (g := fun _ =>
    ((2 ^ r : ℕ) : ℝ) * leibniz C r U V p) fun a _ => ?_).trans_eq ?_)
  · obtain ⟨w,b,b'⟩ := a
    have h := word_product_le C hU hV (List.ofFn w) p b b'
    rw [List.length_ofFn] at h
    rw [jet_apply]
    exact h
  · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← mul_assoc,← Nat.cast_mul]

/-! ### Joined arrays -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [Fintype κ] [Fintype κ'] in
theorem SmoothArray.joined (hU : SmoothArray I U) (hV : SmoothArray I V) :
    SmoothArray I (joined U V) := by
  rintro (a | a)
  exacts [hU a,hV a]

theorem words_joined {β : Type*} [Fintype β] (W : β → List (Fin 4)) (U : M → κ → ℝ)
    (V : M → κ' → ℝ) (p : M) : arrayNorm (words C W (joined U V) p) ≤
      arrayNorm (words C W U p) + arrayNorm (words C W V p) ∧
    arrayNorm (words C W U p) ≤ arrayNorm (words C W (joined U V) p) ∧
    arrayNorm (words C W V p) ≤ arrayNorm (words C W (joined U V) p) := by
  have h : arrayNorm (words C W (joined U V) p) ^ 2 =
    arrayNorm (words C W U p) ^ 2 + arrayNorm (words C W V p) ^ 2 := words_sum C W (joined U V) p
  have h₁ := arrayNorm_nonneg (words C W U p)
  have h₂ := arrayNorm_nonneg (words C W V p)
  have h₃ := arrayNorm_nonneg (words C W (joined U V) p)
  refine ⟨?_,?_,?_⟩ <;> nlinarith [mul_nonneg h₁ h₂]

/-! ### Lengths -/

omit [TopologicalSpace M] in
theorem tensor_length (U : M → κ → ℝ) (V : M → κ' → ℝ) (p : M) :
    arrayNorm (tensorField U V p) = arrayNorm (U p) * arrayNorm (V p) := by
  refine (sq_eq_sq₀ (arrayNorm_nonneg _)
    (mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))).mp ?_
  rw [mul_pow,arrayNorm_sq,arrayNorm_sq,arrayNorm_sq,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_pow _ _ _

omit [TopologicalSpace M] in
theorem joined_length (U : M → κ → ℝ) (V : M → κ' → ℝ) (p : M) :
    arrayNorm (joined U V p) ≤ arrayNorm (U p) + arrayNorm (V p) := by
  have h : arrayNorm (joined U V p) ^ 2 = arrayNorm (U p) ^ 2 + arrayNorm (V p) ^ 2 := by
    rw [arrayNorm_sq,arrayNorm_sq,arrayNorm_sq,Fintype.sum_sum_type]
    rfl
  have h₁ := arrayNorm_nonneg (U p)
  have h₂ := arrayNorm_nonneg (V p)
  have h₃ := arrayNorm_nonneg (joined U V p)
  nlinarith [mul_nonneg h₁ h₂]

end Curvature.Recovery
