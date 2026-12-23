import Curvature.Optical.CutTrace.Rotation
import Curvature.Optical.InitialCap.Uniform

/-!
# Algebra of the uniform half-order arrays

For `st:fd096-3:frame` and `st:fd096-3:expansion`. Bilinear products with
coefficient families preserve the half-order class, since each scalar
component is a finite sum of products of components. The fixed embeddings
then give the bounds in L² and L⁴ for whole arrays.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.InitialCap

open Sharp (X)
open Sharp.ProductEnvelope (cost cost_pos)
open CutTrace (Weak Positive Coefficient multiplierCost multiplierCost_nonneg listSize size)

variable {ι : Type*} {η : ι → ℝ}
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem Coef.reindex {a : ι → X → E} (h : Coef a) {κ : Type*} (j : κ → ι) :
    Coef (fun k => a (j k)) := by
  obtain ⟨K,hK,hb⟩ := h.bound
  exact ⟨fun k => h.smooth _,K,hK,fun k => hb _⟩

/-- The Euclidean norm of a list is at most the sum of its entries. -/
theorem listSize_le {κ : Type*} [Fintype κ] (a : ℝ) (t : κ → X → ℝ) :
    listSize a t ≤ ∑ k, size a (t k) := by
  rw [listSize]
  refine (ENNReal.rpow_le_rpow (Finset.sum_sq_le_sq_sum_of_nonneg
    fun _ _ => zero_le) (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_natCast_mul]
  norm_num

namespace Half
variable {f f' : ι → X → E} {g : ι → X → F}

theorem reindex (h : Half η f) {κ : Type*} (j : κ → ι) :
    Half (fun k => η (j k)) (fun k => f (j k)) := by
  refine ⟨fun k => h.smooth _,fun ℓ => ?_⟩
  obtain ⟨B,hB,hb⟩ := h.bound ℓ
  exact ⟨B,hB,fun k => hb _⟩

theorem clm (h : Half η f) (L : E →L[ℝ] F) : Half η (fun i y => L (f i y)) :=
  ⟨fun i => L.contDiff.comp (h.smooth i),fun ℓ => h.bound (ℓ.comp L)⟩

theorem add (h : Half η f) (k : Half η f') : Half η (fun i y => f i y + f' i y) := by
  refine ⟨fun i => (h.smooth i).add (k.smooth i),fun ℓ => ?_⟩
  obtain ⟨A,hA,ha⟩ := h.bound ℓ
  obtain ⟨B,hB,hb⟩ := k.bound ℓ
  refine ⟨A+B,add_nonneg hA hB,fun i => ?_⟩
  simpa only [map_add,add_mul] using (ha i).add (hb i)

theorem neg (h : Half η f) : Half η (fun i y => -f i y) := h.clm (-ContinuousLinearMap.id ℝ E)

theorem sub (h : Half η f) (k : Half η f') : Half η (fun i y => f i y - f' i y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem zero : Half η (fun _ _ => (0:E)) := by
  refine ⟨fun _ => contDiff_const,fun ℓ => ⟨0,le_rfl,fun i => ⟨by simp,?_,fun φ => ?_⟩⟩⟩
  · simpa only [map_zero] using continuous_const
  · simp [CutTrace.test]

theorem sum {κ : Type*} {s : Finset κ} {u : κ → ι → X → E}
    (h : ∀ k ∈ s, Half η (u k)) : Half η (fun i y => ∑ k ∈ s, u k i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (E := E) (η := η)
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mul {s t : ι → X → ℝ} (hs : Coef s) (ht : Half η t) :
    Half η (fun i y => s i y * t i y) := by
  obtain ⟨K,hK,hc⟩ := hs.coefficient
  obtain ⟨B,hB,hb⟩ := ht.bound (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨fun i => (hs.smooth i).mul (ht.smooth i),fun ℓ =>
    ⟨|ℓ 1| * (multiplierCost K * B),mul_nonneg (abs_nonneg _)
      (mul_nonneg (multiplierCost_nonneg hK) hB),fun i => ?_⟩⟩
  have h := ((hb i).coeff (hc i) (.inl rfl)).scale (ℓ 1)
  have he (r : ℝ) : ℓ r = ℓ 1 * r := by
    conv_lhs => rw [← mul_one r,← smul_eq_mul,map_smul,smul_eq_mul,mul_comm]
  simp_rw [he (_ * _)]
  rw [mul_assoc,mul_assoc]
  exact h

/-- The components in one basis control the entire array. -/
theorem of_basis {κ : Type*} [Fintype κ] (b : Basis κ ℝ E)
    (h : ∀ k, Half η (fun i y => b.repr (f i y) k)) : Half η f := by
  have hh := sum (s := Finset.univ) (η := η)
    (u := fun k i y => ContinuousLinearMap.toSpanSingleton ℝ (b k) (b.repr (f i y) k))
    fun k _ => (h k).clm _
  refine cast (congrArg (Half η) (funext fun i => funext fun y => ?_)) hh
  exact b.sum_repr (f i y)

omit [NormedAddCommGroup G] [NormedSpace ℝ G] in
theorem expand [NormedAddCommGroup G] [NormedSpace ℝ G] {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (b : Basis κ ℝ E) (c : Basis κ' ℝ F) (B : E →L[ℝ] F →L[ℝ] G) (v : E) (w : F) :
    B v w = ∑ k : κ × κ', (b.repr v k.1 * c.repr w k.2) • B (b k.1) (c k.2) := by
  conv_lhs => rw [← b.sum_repr v,← c.sum_repr w]
  rw [Fintype.sum_prod_type]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,mul_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem bilin (B : E →L[ℝ] F →L[ℝ] G) {a : ι → X → E} (ha : Coef a) (h : Half η g) :
    Half η (fun i y => B (a i y) (g i y)) := by
  let b := finBasis ℝ E
  let c := finBasis ℝ F
  have hh := sum (s := Finset.univ) (η := η)
    (u := fun (k : Fin (finrank ℝ E) × Fin (finrank ℝ F)) i y =>
      ContinuousLinearMap.toSpanSingleton ℝ (B (b k.1) (c k.2))
        (LinearMap.toContinuousLinearMap (b.coord k.1) (a i y) *
          LinearMap.toContinuousLinearMap (c.coord k.2) (g i y)))
    fun k _ => (mul (ha.clm _) (h.clm _)).clm _
  refine cast (congrArg (Half η) (funext fun i => funext fun y => ?_)) hh
  exact (expand b c B (a i y) (g i y)).symm

theorem bilin' (B : F →L[ℝ] E →L[ℝ] G) {a : ι → X → E} (h : Half η g) (ha : Coef a) :
    Half η (fun i y => B (g i y) (a i y)) := bilin B.flip ha h

omit [FiniteDimensional ℝ E] in
theorem smul {s : ι → X → ℝ} (hs : Coef s) (h : Half η g) : Half η (fun i y => s i y • g i y) :=
  bilin (ContinuousLinearMap.lsmul ℝ ℝ) hs h

omit [FiniteDimensional ℝ F] in
theorem smul' {t : ι → X → ℝ} {a : ι → X → E} (h : Half η t) (ha : Coef a) :
    Half η (fun i y => t i y • a i y) :=
  bilin' (ContinuousLinearMap.lsmul ℝ ℝ) h ha

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem scalar_lp {t : ι → X → ℝ} (h : Half η t) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
    eLpNorm (t i) 2 volume ≤ ENNReal.ofReal (C * η i) ∧
    eLpNorm (t i) 4 volume ≤ ENNReal.ofReal (C * η i) := by
  obtain ⟨B,hB,hb⟩ := h.bound (ContinuousLinearMap.id ℝ ℝ)
  have hc := cost_pos
  refine ⟨B + cost*B,by positivity,fun i => ?_⟩
  have hp := positive_of_weak (hb i)
  have hn := (hb i).nonneg
  refine ⟨hp.two.trans (ENNReal.ofReal_le_ofReal ?_),hp.four.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [add_mul,mul_assoc]
    exact le_add_of_nonneg_right (mul_nonneg hc.le hn)
  · rw [add_mul,mul_assoc]
    exact le_add_of_nonneg_left hn

omit [FiniteDimensional ℝ F] in
/-- The two fixed Lebesgue bounds for a whole array. -/
theorem lp (h : Half η f) (hη : ∀ i, 0 ≤ η i) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
    eLpNorm (f i) 2 volume ≤ ENNReal.ofReal (C * η i) ∧
    eLpNorm (f i) 4 volume ≤ ENNReal.ofReal (C * η i) := by
  let b := finBasis ℝ E
  let t (k : Fin (finrank ℝ E)) (i : ι) (y : X) : ℝ :=
    LinearMap.toContinuousLinearMap (b.coord k) (f i y)
  have ht (k) : Half η (t k) := h.clm _
  choose C hC hc using fun k => (ht k).scalar_lp
  refine ⟨∑ k, ‖b k‖ * C k,Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (hC k),
    fun i => ?_⟩
  have hv (y : X) : ‖f i y‖ ≤ ∑ k, ‖b k‖ * ‖t k i y‖ := by
    conv_lhs => rw [← b.sum_repr (f i y)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul,mul_comm]
    exact le_rfl
  have hp {p : ℝ≥0∞} (h₁ : 1 ≤ p)
      (hb : ∀ k, eLpNorm (t k i) p volume ≤ ENNReal.ofReal (C k * η i)) :
      eLpNorm (f i) p volume ≤ ENNReal.ofReal ((∑ k, ‖b k‖ * C k) * η i) := by
    refine (eLpNorm_mono_real hv).trans ?_
    have hs := eLpNorm_sum_le (μ := volume) (p := p) (s := Finset.univ)
      (f := fun k y => ‖b k‖ * ‖t k i y‖)
      (fun k _ => (((ht k).smooth i).continuous.norm.const_mul _).aestronglyMeasurable) h₁
    rw [show (∑ k, fun y => ‖b k‖ * ‖t k i y‖) = fun y => ∑ k, ‖b k‖ * ‖t k i y‖ from
      funext fun y => Finset.sum_apply _ _ _] at hs
    refine hs.trans ?_
    rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg
      (mul_nonneg (norm_nonneg _) (hC k)) (hη i)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc]
    exact scaled (norm_nonneg _) (hb k)
  exact ⟨hp one_le_two fun k => (hc k i).1,hp (by norm_num) fun k => (hc k i).2⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem listed {κ : Type*} [Fintype κ] {t : κ → ι → X → ℝ} (h : ∀ k, Half η (t k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, listSize (1/2) (fun k => t k i) ≤ ENNReal.ofReal (C * η i) := by
  choose B hB hb using fun k => (h k).bound (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨∑ k, B k,Finset.sum_nonneg fun k _ => hB k,fun i => ?_⟩
  rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg fun k _ => (hb k i).nonneg]
  exact (listSize_le _ _).trans (Finset.sum_le_sum fun k _ => (hb k i).size_le)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem of_listed {κ : Type*} [Fintype κ] {t : κ → ι → X → ℝ} (ht : ∀ k i, ContDiff ℝ ∞ (t k i))
    {C : ℝ} (hC : 0 ≤ C) (hη : ∀ i, 0 ≤ η i)
    (h : ∀ i, listSize (1/2) (fun k => t k i) ≤ ENNReal.ofReal (C * η i)) (k : κ) :
    Half η (t k) := by
  refine ⟨ht k,fun ℓ => ⟨|ℓ 1| * C,by positivity,fun i => ?_⟩⟩
  have hw : Weak (1/2) (t k i) (C * η i) := Weak.of_size (mul_nonneg hC (hη i))
    (ht k i).continuous ((CutTrace.size_entry_le_listSize _ _ k).trans (h i))
  have he (r : ℝ) : ℓ r = ℓ 1 * r := by
    conv_lhs => rw [← mul_one r,← smul_eq_mul,map_smul,smul_eq_mul,mul_comm]
  simp_rw [he (t k i _)]
  rw [mul_assoc]
  exact hw.scale _

end Half

/-- A bounded smooth family with half-order derivative is a coefficient family. -/
theorem Coef.of_derivative [FiniteDimensional ℝ E] {a : ι → X → E} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hb : ∃ K : ℝ, ∀ i y, ‖a i y‖ ≤ K) (hη : ∀ i, 0 ≤ η i) (hη' : ∃ T : ℝ, ∀ i, η i ≤ T)
    (h : Half η (fun i y => fderiv ℝ (a i) y)) : Coef a := by
  obtain ⟨K,hK⟩ := hb
  obtain ⟨T,hT⟩ := hη'
  obtain ⟨C,hC,hc⟩ := h.lp hη
  refine ⟨ha,|K| + C * |T|,by positivity,fun i => ⟨fun y => (hK i y).trans ((le_abs_self K).trans
    (le_add_of_nonneg_right (by positivity))),(hc i).1.trans (ENNReal.ofReal_le_ofReal ?_)⟩⟩
  exact (mul_le_mul_of_nonneg_left ((hT i).trans (le_abs_self T)) hC).trans
    (le_add_of_nonneg_left (abs_nonneg _))

end Curvature.Optical.InitialCap
