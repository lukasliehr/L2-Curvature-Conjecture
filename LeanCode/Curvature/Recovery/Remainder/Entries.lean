import Curvature.Recovery.Setting.Norms

/-!
# Norms of finite families and of their entries

Lemma `st:fd179-1:entries`. For functions `u_l` with values in normed spaces `E_l` the function
`U = (u_l)` takes its values in the orthogonal sum of the `E_l`. Its norm in `L^p` lies between the
norms of the entries and their sum, also under an outer norm or a supremum. In `L²` the squares add.
The full length of a matrix with skew lowered entries is `√2` times the length above the diagonal,
and raising an index with `diag(-1,1,1,1)` does not change lengths. Ordered derivatives of the
entries preserve these relations, since their coefficients are constant signs.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold NNReal
noncomputable section

namespace Curvature.Recovery

open Connection (Mat Setting Skew lower sign)
open Connection.Words (composite)
open DivCurl (arrayNorm arrayNorm_eq arrayNorm_nonneg arrayNorm_sq)
open Strategy (Pair)

/-! ### Families of functions -/

section Families

variable {X J : Type*} [Fintype J] {E : J → Type*} [∀ l, NormedAddCommGroup (E l)]

/-- The function `U = (u_l)` with values in the orthogonal sum of the spaces `E_l`. -/
def orthogonalSum (u : ∀ l, X → E l) (x : X) : PiLp 2 E := WithLp.toLp 2 fun l => u l x

theorem orthogonalSum_sq (u : ∀ l, X → E l) (x : X) :
    ‖orthogonalSum u x‖ ^ 2 = ∑ l, ‖u l x‖ ^ 2 := PiLp.norm_sq_eq_of_L2 E _

theorem orthogonalSum_le (u : ∀ l, X → E l) (x : X) : ‖orthogonalSum u x‖ ≤ ∑ l, ‖u l x‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [orthogonalSum_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

variable [MeasurableSpace X] {μ : Measure X} {u : ∀ l, X → E l} {p : ℝ≥0∞}

/-- The square of an `L²` norm as an integral. -/
theorem extended_two {F : Type*} [NormedAddCommGroup F] (f : X → F) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (two_ne_zero (α := ℝ≥0))

/-- The norm of an entry is at most the norm of the family. -/
theorem entry_le_family (u : ∀ l, X → E l) (l : J) (p : ℝ≥0∞) :
    eLpNorm (u l) p μ ≤ eLpNorm (orthogonalSum u) p μ :=
  eLpNorm_mono fun x => PiLp.norm_apply_le (orthogonalSum u x) l

/-- The norm of the family is at most the sum of the norms of its entries. -/
theorem family_le_entries (hp : 1 ≤ p) (hu : ∀ l, AEStronglyMeasurable (u l) μ) :
    eLpNorm (orthogonalSum u) p μ ≤ ∑ l, eLpNorm (u l) p μ :=
  (extended_sum hp (fun l => (hu l).norm)
    (.of_forall fun x => orthogonalSum_le u x)).trans_eq
      (Finset.sum_congr rfl fun _ _ => eLpNorm_norm _)

/-- In `L²` the squares of the norms add. -/
theorem family_two (hu : ∀ l, AEStronglyMeasurable (u l) μ) :
    eLpNorm (orthogonalSum u) 2 μ ^ 2 = ∑ l, eLpNorm (u l) 2 μ ^ 2 := by
  simp only [extended_two]
  rw [← lintegral_finsetSum' _ fun l _ => (hu l).enorm.pow_const 2]
  refine lintegral_congr fun x => ?_
  have h := congrArg ENNReal.ofReal (orthogonalSum_sq u x)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using h

/-- In `L²` the sum of the norms of the entries costs the factor `√|J|`. -/
theorem entries_two (hu : ∀ l, AEStronglyMeasurable (u l) μ) : ∑ l, eLpNorm (u l) 2 μ ≤
    ENNReal.ofReal √(Fintype.card J) * eLpNorm (orthogonalSum u) 2 μ := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow,family_two hu,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun l => eLpNorm (u l) 2 μ)
    (one_le_two (α := ℝ))
  norm_num at h
  simpa using h

end Families

section Outer

variable {T J : Type*} [Fintype J] {E : J → Type*} [∀ l, NormedAddCommGroup (E l)]
  {Y : T → Type*} [∀ t, MeasurableSpace (Y t)] {m : ∀ t, Measure (Y t)} {v : ∀ l t, Y t → E l}
  {p q : ℝ≥0∞}

/-- The comparison with an entry under a supremum. -/
theorem sup_entry_le (v : ∀ l t, Y t → E l) (l : J) (p : ℝ≥0∞) :
    ⨆ t, eLpNorm (v l t) p (m t) ≤ ⨆ t, eLpNorm (orthogonalSum fun l => v l t) p (m t) :=
  iSup_mono fun t => entry_le_family (fun l => v l t) l p

/-- The comparison with the sum of the entries under a supremum. -/
theorem sup_le_entries (hp : 1 ≤ p) (hv : ∀ l t, AEStronglyMeasurable (v l t) (m t)) :
    ⨆ t, eLpNorm (orthogonalSum fun l => v l t) p (m t) ≤ ∑ l, ⨆ t, eLpNorm (v l t) p (m t) :=
  iSup_le fun t => (family_le_entries hp fun l => hv l t).trans
    (Finset.sum_le_sum fun l _ => le_iSup (fun t => eLpNorm (v l t) p (m t)) t)

variable [MeasurableSpace T] {ν : Measure T}

/-- The comparison with an entry under an outer norm. -/
theorem mixed_entry_le (v : ∀ l t, Y t → E l) (l : J) (p q : ℝ≥0∞) :
    eLpNorm (fun t => eLpNorm (v l t) p (m t)) q ν ≤
      eLpNorm (fun t => eLpNorm (orthogonalSum fun l => v l t) p (m t)) q ν :=
  eLpNorm_mono_enorm fun t => entry_le_family (fun l => v l t) l p

/-- The comparison with the sum of the entries under an outer norm. -/
theorem mixed_le_entries (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hv : ∀ l t, AEStronglyMeasurable (v l t) (m t))
    (hn : ∀ l, AEMeasurable (fun t => eLpNorm (v l t) p (m t)) ν) :
    eLpNorm (fun t => eLpNorm (orthogonalSum fun l => v l t) p (m t)) q ν ≤
      ∑ l, eLpNorm (fun t => eLpNorm (v l t) p (m t)) q ν := by
  refine (eLpNorm_mono_enorm (g := ∑ l, fun t => eLpNorm (v l t) p (m t)) fun t => ?_).trans
    (eLpNorm_sum_le (fun l _ => (hn l).aestronglyMeasurable) hq)
  rw [Finset.sum_apply]
  exact family_le_entries hp fun l => hv l t

end Outer

/-! ### Real arrays -/

section Arrays

variable {X κ : Type*} [Fintype κ]

/-- The Euclidean length of a real array is the norm of the family of its entries. -/
theorem array_family (U : X → κ → ℝ) (x : X) :
    arrayNorm (U x) = ‖orthogonalSum (fun b x => U x b) x‖ := arrayNorm_eq _

variable [MeasurableSpace X] {μ : Measure X} {U : X → κ → ℝ} {p : ℝ≥0∞}

/-- The comparisons for the entries of a real array. -/
theorem array_entry_bounds (hU : ∀ b, AEStronglyMeasurable (fun x => U x b) μ) :
    (∀ b (p : ℝ≥0∞), eLpNorm (fun x => U x b) p μ ≤ eLpNorm (fun x => arrayNorm (U x)) p μ) ∧
    (1 ≤ p → eLpNorm (fun x => arrayNorm (U x)) p μ ≤ ∑ b, eLpNorm (fun x => U x b) p μ) ∧
    eLpNorm (fun x => arrayNorm (U x)) 2 μ ^ 2 = ∑ b, eLpNorm (fun x => U x b) 2 μ ^ 2 ∧
    ∑ b, eLpNorm (fun x => U x b) 2 μ ≤
      ENNReal.ofReal √(Fintype.card κ) * eLpNorm (fun x => arrayNorm (U x)) 2 μ := by
  simp only [array_family,eLpNorm_norm]
  exact ⟨fun b p => entry_le_family (fun b x => U x b) b p,fun hp => family_le_entries hp hU,
    family_two hU,entries_two hU⟩

end Arrays

/-! ### Skew matrices and index raising -/

section Shapes

variable {X β ι κ : Type*}

/-- The entries above the diagonal of a family of matrices. -/
def strict (V : ι → X → Mat) (x : X) (a : ι × Pair) : ℝ := V a.1 x a.2.val.1 a.2.val.2

/-- The operators `𝓓_b` on functions, applied to every entry of an array. -/
def operated (𝓓 : β → (X → ℝ) → X → ℝ) (U : X → κ → ℝ) (x : X) (a : β × κ) : ℝ :=
  𝓓 a.1 (fun y => U y a.2) x

variable [Fintype β] [Fintype ι] {𝓓 : β → (X → ℝ) → X → ℝ} {V : ι → X → Mat}

/-- For matrices with skew lowered entries the full length is `√2` times the length above the
diagonal. This persists for operators `𝓓_b` with `𝓓_b(-f) = -𝓓_b f` on the entries, such as ordered
derivatives. -/
theorem operated_skew (h𝓓 : ∀ b i α β, 𝓓 b (fun x => -V i x α β) = fun x => -𝓓 b (V i · α β) x)
    (hV : ∀ i x α β, V i x α β = -V i x β α) (x : X) :
    arrayNorm (operated 𝓓 (matrices V) x) = √2 * arrayNorm (operated 𝓓 (strict V) x) := by
  have hs := skew_squares (ι := β × ι)
    (V := fun a => lower (Matrix.of fun α β => 𝓓 a.1 (V a.2 · α β) x)) fun a α β => by
      simp only [lower,Matrix.of_apply,← mul_assoc,Connection.sign_mul,one_mul]
      rw [← congrFun (h𝓓 a.1 a.2 β α) x]
      exact congrArg (fun f => 𝓓 a.1 f x) (funext fun y => hV a.2 y α β)
  simp only [lower,Matrix.of_apply,← mul_assoc,mul_pow,sq (sign _),Connection.sign_mul,
    one_mul] at hs
  rw [arrayNorm,arrayNorm,← Real.sqrt_mul zero_le_two]
  refine congrArg Real.sqrt (((Equiv.prodAssoc β ι _).sum_comp _).symm.trans (hs.trans ?_))
  exact congrArg (2 * ·) ((Equiv.prodAssoc β ι _).sum_comp fun a => operated 𝓓 (strict V) x a ^ 2)

/-- Raising the first index of the matrices with `diag(-1,1,1,1)` does not change the length. This
persists for operators `𝓓_b` with `𝓓_b(-f) = -𝓓_b f` on the entries. -/
theorem operated_raise
    (h𝓓 : ∀ b i α β, 𝓓 b (fun x => -V i x α β) = fun x => -𝓓 b (V i · α β) x) (x : X) :
    arrayNorm (operated 𝓓 (matrices fun i x => lower (V i x)) x) =
      arrayNorm (operated 𝓓 (matrices V) x) := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun ⟨b,i,α,β⟩ _ => ?_)
  change 𝓓 b (fun y => sign α * V i y α β) x ^ 2 = 𝓓 b (V i · α β) x ^ 2
  unfold sign
  split_ifs
  · simp only [neg_one_mul,h𝓓,neg_sq]
  · simp only [one_mul]

omit [Fintype β] [Fintype ι] in
theorem operated_id [Fintype κ] (U : X → κ → ℝ) (x : X) :
    arrayNorm (operated (fun (_ : Unit) f => f) U x) = arrayNorm (U x) := by
  simp only [arrayNorm,Fintype.sum_prod_type,Fintype.sum_unique,operated]

omit [Fintype β] in
/-- For matrices with skew lowered entries the full length is `√2` times the length above the
diagonal. -/
theorem skew_length (hV : ∀ i x α β, V i x α β = -V i x β α) (x : X) :
    arrayNorm (matrices V x) = √2 * arrayNorm (strict V x) := by
  simpa only [operated_id] using
    operated_skew (𝓓 := fun (_ : Unit) f => f) (fun _ _ _ _ => rfl) hV x

omit [Fintype β] in
/-- Raising the first index of the matrices with `diag(-1,1,1,1)` does not change the length. -/
theorem raise_length (V : ι → X → Mat) (x : X) :
    arrayNorm (matrices (fun i x => lower (V i x)) x) = arrayNorm (matrices V x) := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun ⟨i,α,β⟩ _ => ?_)
  change (sign α * V i x α β) ^ 2 = V i x α β ^ 2
  rw [mul_pow,sq (sign α),Connection.sign_mul,one_mul]

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

theorem extended_scale {F G : Y → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ y, F y = c * G y) (p : ℝ≥0∞) :
    eLpNorm F p μ = ENNReal.ofReal c * eLpNorm G p μ := by
  rw [← Real.enorm_of_nonneg hc,← eLpNorm_const_smul]
  exact congrArg (eLpNorm · p μ) (funext h)

/-- The norm of a skew array on any measure domain `j : Y → X`, for example a leaf, is `√2` times
the norm of the entries above the diagonal, also after ordered differentiation. -/
theorem skew_norm (h𝓓 : ∀ b i α β, 𝓓 b (fun x => -V i x α β) = fun x => -𝓓 b (V i · α β) x)
    (hV : ∀ i x α β, V i x α β = -V i x β α) (j : Y → X) (p : ℝ≥0∞) :
    eLpNorm (fun y => arrayNorm (matrices V (j y))) p μ =
        ENNReal.ofReal √2 * eLpNorm (fun y => arrayNorm (strict V (j y))) p μ ∧
      eLpNorm (fun y => arrayNorm (operated 𝓓 (matrices V) (j y))) p μ =
        ENNReal.ofReal √2 * eLpNorm (fun y => arrayNorm (operated 𝓓 (strict V) (j y))) p μ :=
  ⟨extended_scale (Real.sqrt_nonneg _) (fun y => skew_length hV (j y)) p,
    extended_scale (Real.sqrt_nonneg _) (fun y => operated_skew h𝓓 hV (j y)) p⟩

end Shapes

/-! ### Words of frame derivatives and the norms on leaves -/

section Words

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {β ι : Type*} [Fintype β] [Fintype ι] {V : ι → M → Mat}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem composite_odd (e : Fin 4 → ∀ p : M, TangentSpace I p) (W : List (Fin 4)) (f : M → ℝ) :
    composite I e W (fun p => -f p) = fun p => -composite I e W f p := by
  induction W with
  | nil => rfl
  | cons μ W ih =>
    funext p
    simp only [composite,ih,Connection.D]
    rw [mvfderiv_fun_neg]
    rfl

/-- Skew arrays after derivatives along frame words. -/
theorem words_skew (W : β → List (Fin 4)) (hV : ∀ i p α β, V i p α β = -V i p β α) (p : M) :
    arrayNorm (words C W (matrices V) p) = √2 * arrayNorm (words C W (strict V) p) :=
  operated_skew (𝓓 := fun b => composite I C.e (W b)) (fun _ _ _ _ => composite_odd _ _ _) hV p

/-- Raising an index of an array after derivatives along frame words. -/
theorem words_raise (W : β → List (Fin 4)) (V : ι → M → Mat) (p : M) :
    arrayNorm (words C W (matrices fun i p => lower (V i p)) p) =
      arrayNorm (words C W (matrices V) p) :=
  operated_raise (𝓓 := fun b => composite I C.e (W b)) (fun _ _ _ _ => composite_odd _ _ _) p

end Words

section Leafwise

variable {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)] {M κ τ : Type*}
  [Fintype κ] [Fintype τ] (ℓ : Leaves J P M) {U : M → κ → ℝ} {V : M → τ → ℝ}

theorem outer_scale {T : Type*} [MeasurableSpace T] {ν : Measure T} (c : ℝ≥0) (f : T → ℝ≥0∞)
    (q : ℝ≥0∞) : eLpNorm (fun t => c * f t) q ν = c * eLpNorm f q ν := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  refine le_antisymm (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (.of_forall fun t => by simp) q)
    (ENNReal.mul_le_of_le_div' ?_)
  rw [ENNReal.div_eq_inv_mul,← ENNReal.coe_inv hc]
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (.of_forall fun t => ?_) q
  rw [enorm_eq_self,enorm_eq_self,← mul_assoc,← ENNReal.coe_mul,inv_mul_cancel₀ hc]
  simp

/-- A constant factor between the lengths of two arrays passes to all norms on the leaves. -/
theorem Leaves.scale {c : ℝ} (hc : 0 ≤ c) (h : ∀ p, arrayNorm (U p) = c * arrayNorm (V p)) :
    (∀ p s, ℓ.slice p U s = ENNReal.ofReal c * ℓ.slice p V s) ∧
    (∀ p, ℓ.sup p U = ENNReal.ofReal c * ℓ.sup p V) ∧
    (∀ q p, ℓ.mixed q p U = ENNReal.ofReal c * ℓ.mixed q p V) ∧
    ℓ.bulk U = ENNReal.ofReal c * ℓ.bulk V ∧ ℓ.total U = ENNReal.ofReal c * ℓ.total V := by
  have hs (p : ℝ≥0∞) (s : J) : ℓ.slice p U s = ENNReal.ofReal c * ℓ.slice p V s :=
    extended_scale hc (fun x => h (ℓ.map s x)) p
  have he (p : M) : ‖arrayNorm (U p)‖ₑ = ENNReal.ofReal c * ‖arrayNorm (V p)‖ₑ := by
    rw [h,enorm_mul,Real.enorm_of_nonneg hc]
  refine ⟨hs,fun p => ?_,fun q p => ?_,?_,?_⟩
  · simp only [Leaves.sup,hs,ENNReal.mul_iSup]
  · simp only [Leaves.mixed]
    rw [funext (hs p)]
    exact outer_scale _ _ _
  · simp only [Leaves.bulk,he,ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two (α := ℝ)),mul_assoc]
    simp only [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (zero_le_two (α := ℝ))
      ENNReal.ofReal_ne_top)]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul]
    norm_num
  · simp only [Leaves.total,he,ENNReal.mul_iSup]

end Leafwise

end Curvature.Recovery
