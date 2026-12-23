import Curvature.ProductSlab.FixedConnection.Leaves
import Curvature.ProductSlab.Sources.TimeNorms

/-!
# Fixed-phase estimates in the gradient dual and the mixed norm

Corollary `st:improve2B:fixed:connection`. Let A be the connection array of fixed-phase atom data,
and let the entries of a smooth real array B have birth representations. With the curl c of B and
`E = A - c`, the arrays `Q_ij(a,a')` and `∑ₗ (e_ma_l)(e_la'_k)` of the entries of A are bounded in
the gradient dual by `C_K r²`, and A and dB in `L²_tL⁷` by `C_K r`, if the budgets, the linear norms
and the remainder E have the sizes r and r². The constant depends only on K.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Impulse (along)
open Recovery.ArrayDual
open Restart.Completed (ofFunction)
open Wave (Point)
open Wave.Normal

/-- The constant `C_K` of Corollary `st:improve2B:fixed:connection`. -/
def connectionConstant (K : ℝ) : ℝ :=
  3240 * (2187 * atomConstant K * K ^ 2 + 132 * K ^ 2 * (K + K ^ 2)) +
    (163 * atomConstant K * K + K)

private theorem atom_nonneg (K : ℝ) : 0 ≤ atomConstant K :=
  le_max_of_le_right (mul_nonneg (by positivity) (geometric_nonneg (by norm_num)))

/-- The norm of the maximum of two extended functions of which the first is measurable. -/
theorem norm_max_le {T : Type*} [MeasurableSpace T] {ν : Measure T} {f g : T → ℝ≥0∞}
    (hf : AEMeasurable f ν) :
    eLpNorm (fun t => max (f t) (g t)) 2 ν ≤ eLpNorm f 2 ν + eLpNorm g 2 ν := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [square_extended]
  calc ∫⁻ t, max (f t) (g t) ^ 2 ∂ν ≤ ∫⁻ t, (f t ^ 2 + g t ^ 2) ∂ν := by
        refine lintegral_mono fun t => ?_
        rcases max_choice (f t) (g t) with h | h
        · rw [h]
          exact le_self_add
        · rw [h]
          exact le_add_self
    _ = eLpNorm f 2 ν ^ 2 + eLpNorm g 2 ν ^ 2 := by
      rw [lintegral_add_left' (hf.pow_const 2),square_extended,square_extended]
    _ ≤ _ := by
      rw [add_sq]
      exact add_le_add_left (le_add_right le_rfl) _

section Potential

variable {S K : ℝ} {P : Product S} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] {D : AtomData P K X} {b b' : Point 3 → ℝ}
    {h h' : Births S → X}

/-- The bounds of Theorem `st:improve2B:fixed:potential` for two smooth real potentials with their
classical derivatives. -/
theorem real_potential (hb : ContDiffOn ℝ ∞ b (strip 0 S)) (hb' : ContDiffOn ℝ ∞ b' (strip 0 S))
    (H : D.BirthRepresentation (ofFunction volume (openStrip 0 S) fun p => ((b p : ℝ) : ℂ)) h)
    (H' : D.BirthRepresentation (ofFunction volume (openStrip 0 S) fun p => ((b' p : ℝ) : ℂ)) h') :
    P.mixed 2 7 (P.grad b) ≤
      ENNReal.ofReal (atomConstant K * ∫ γ, D.budget (h γ) ∂birthMeasure S) ∧
    ∀ k l, P.FormBound (fun m p => ((P.d m (P.d k b) p : ℝ) : ℂ))
      (fun m p => ((P.d m (P.d l b') p : ℝ) : ℂ))
      (ENNReal.ofReal (atomConstant K * ((∫ γ, D.budget (h γ) ∂birthMeasure S) *
        ∫ γ, D.budget (h' γ) ∂birthMeasure S))) := by
  have g₁ {b : Point 3 → ℝ} (hb : ContDiffOn ℝ ∞ b (strip 0 S)) :=
    Product.WeakGradient.of_real (P := P) hb
  have g₂ {b : Point 3 → ℝ} (hb : ContDiffOn ℝ ∞ b (strip 0 S)) (i k : Fin 3) :
      along (P.smooth_frame i) (along (P.smooth_frame k)
        (ofFunction volume (openStrip 0 S) fun p => ((b p : ℝ) : ℂ))) =
      ofFunction volume (openStrip 0 S) fun p => ((P.d i (P.d k b) p : ℝ) : ℂ) := by
    rw [(g₁ hb).weak k]
    exact (g₁ (P.d_smooth hb k)).weak i
  obtain ⟨-,h₁,h₂⟩ := represented_potential H H' (v := fun i p => ((P.d i b p : ℝ) : ℂ))
    (w := fun i k p => ((P.d i (P.d k b) p : ℝ) : ℂ))
    (w' := fun i k p => ((P.d i (P.d k b') p : ℝ) : ℂ)) (g₁ hb).square
    (fun i k => (g₁ (P.d_smooth hb k)).square i) (fun i k => (g₁ (P.d_smooth hb' k)).square i)
    (g₁ hb).weak (g₂ hb) (g₂ hb')
  refine ⟨le_of_eq_of_le (eLpNorm_congr_ae ?_) h₁,h₂⟩
  refine .of_forall fun t => eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  exact congrArg _ (Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (Complex.norm_real (P.d i b (t,x))).symm)

end Potential

section Times

variable {S : ℝ} {P : Product S}

/-- An essential bound in time holds on almost every leaf. -/
theorem mixed_top_ae {W : Type*} [NormedAddCommGroup W] {f : Point 3 → W} {q : ℝ≥0∞} {c : ℝ≥0∞}
    (h : P.mixed ⊤ q f ≤ c) : ∀ᵐ t ∂volume.restrict (Icc 0 S), P.sliceNorm q f t ≤ c := by
  filter_upwards [ae_le_eLpNormEssSup (f := P.sliceNorm q f)
    (μ := volume.restrict (Icc 0 S))] with t ht
  rw [enorm_eq_self] at ht
  exact ht.trans (eLpNorm_exponent_top.symm.trans_le h)

/-- The norm in `L²(dt)` of a constant on `[0,S]` with `S ≤ 1`. -/
theorem const_time (P : Product S) (c : ℝ) :
    eLpNorm (fun _ : ℝ => c) 2 (volume.restrict (Icc 0 S)) ≤ ENNReal.ofReal |c| := by
  rcases eq_or_ne (volume.restrict (Icc 0 S)) 0 with h | h
  · rw [h,eLpNorm_measure_zero]
    exact zero_le
  · rw [eLpNorm_const c two_ne_zero h,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
      Real.enorm_eq_ofReal_abs]
    refine mul_le_of_le_one_right' (ENNReal.rpow_le_one ?_ (by positivity))
    exact ENNReal.ofReal_le_one.mpr P.le_one

/-- The norm in `L²(dt)` of a double sum of measurable functions with product bounds. -/
theorem double_time {ι : Type*} [Fintype ι] {ν : Measure ℝ} {H : ι → ι → ℝ → ℝ}
    (hm : ∀ u w, Measurable (H u w)) {c : ℝ} {p : ι → ℝ} (hc : 0 ≤ c) (hp : ∀ u, 0 ≤ p u)
    (hn : ∀ u w, eLpNorm (H u w) 2 ν ≤ ENNReal.ofReal (c * (p u * p w))) :
    eLpNorm (fun t => ∑ u, ∑ w, H u w t) 2 ν ≤ ENNReal.ofReal (c * (∑ u, p u) ^ 2) := by
  have hs {F : ι → ℝ → ℝ} (hF : ∀ u, Measurable (F u)) :
      eLpNorm (fun t => ∑ u, F u t) 2 ν ≤ ∑ u, eLpNorm (F u) 2 ν := by
    rw [← Finset.sum_fn]
    exact eLpNorm_sum_le (fun u _ => (hF u).aestronglyMeasurable) one_le_two
  refine (hs fun u => Finset.measurable_fun_sum _ fun w _ => hm u w).trans
    ((Finset.sum_le_sum fun u _ => (hs (hm u)).trans (Finset.sum_le_sum fun w _ => hn u w)).trans
      (le_of_eq ?_))
  have h₀ (u w : ι) : 0 ≤ c * (p u * p w) := mul_nonneg hc (mul_nonneg (hp u) (hp w))
  rw [sq,Finset.sum_mul_sum,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg fun u _ =>
    mul_nonneg hc (Finset.sum_nonneg fun w _ => mul_nonneg (hp u) (hp w))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg fun w _ => h₀ u w]

end Times

section Result

variable {S K r : ℝ} {P : Product S} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] (D : AtomData P K X) {B : Point 3 → Entries}
    (hB : ContDiffOn ℝ ∞ B (strip 0 S)) {h : Fin 3 × Slot → Births S → X}
    (hh : ∀ a, D.BirthRepresentation
      (ofFunction volume (openStrip 0 S) fun p => ((B p a : ℝ) : ℂ)) (h a))

include hB hh

/-- Common majorants for all null forms of second derivatives of the entries of the potential. -/
theorem AtomData.curl_majorants : ∃ H : Fin 3 × Fin 3 × Slot → Fin 3 × Fin 3 × Slot → ℝ → ℝ,
    (∀ u w, Measurable (H u w)) ∧ (∀ u w t, 0 ≤ H u w t) ∧
    (∀ u w, eLpNorm (H u w) 2 (volume.restrict (Icc 0 S)) ≤ ENNReal.ofReal (atomConstant K *
      ((∫ γ, D.budget (h u.2 γ) ∂birthMeasure S) * ∫ γ, D.budget (h w.2 γ) ∂birthMeasure S))) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ u w i j, dualNorm (fun x => P.leaf (t,x))
      (fun x => P.curlForm B u w i j (t,x)) ≤ ENNReal.ofReal (H u w t) := by
  choose H hm h₀ hn hb using fun u w : Fin 3 × Fin 3 × Slot =>
    (real_potential (Product.entry_smooth hB u.2) (Product.entry_smooth hB w.2) (hh u.2)
      (hh w.2)).2 u.1 w.1
  refine ⟨H,hm,h₀,hn,?_⟩
  filter_upwards [ae_all_iff.mpr fun u => ae_all_iff.mpr fun w => hb u w,
    ae_restrict_mem measurableSet_Icc] with t hb ht u w i j
  exact dual_le_of_form ht i j fun v hv hs => (hb u w i j v hv hs).2

/-- The cubic error of the entries of the quadratic arrays. -/
def cubicError (K r : ℝ) : ℝ := (K * r ^ 2 + K * r * (K * r)) * (K * r + K * r) * K

omit hB hh in
theorem cubicError_nonneg (D : AtomData P K X) (h₀ : 0 < r) : 0 ≤ cubicError K r := by
  have hK : 0 < K := zero_lt_one.trans_le D.one_le
  rw [cubicError]
  positivity

omit hh in
/-- All entries of the two arrays on almost every leaf. -/
theorem AtomData.entries_dual (h₀ : 0 < r)
    {H : Fin 3 × Fin 3 × Slot → Fin 3 × Fin 3 × Slot → ℝ → ℝ} (hH₀ : ∀ u w t, 0 ≤ H u w t)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ u w i j, dualNorm (fun x => P.leaf (t,x))
      (fun x => P.curlForm B u w i j (t,x)) ≤ ENNReal.ofReal (H u w t))
    (linear : P.mixed ⊤ 6 D.A + P.mixed ⊤ 2 (P.grad D.A) + P.mixed ⊤ 6 (P.grad B) +
      P.mixed ⊤ 2 (P.grad₂ B) ≤ ENNReal.ofReal (K * r))
    (rest : P.mixed ⊤ 3 (P.grad fun p => D.A p - P.curl B p) ≤ ENNReal.ofReal (K * r ^ 2)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 S),
      (∀ a, dualNorm (fun x => P.leaf (t,x)) (fun x => P.nullArray D.A a (t,x)) ≤
        ENNReal.ofReal (243 * ∑ u, ∑ w, H u w t + 66 * cubicError K r)) ∧
      ∀ a, dualNorm (fun x => P.leaf (t,x)) (fun x => P.crossArray D.A a (t,x)) ≤
        ENNReal.ofReal (243 * ∑ u, ∑ w, H u w t + 66 * cubicError K r) := by
  have hK : 0 < K := zero_lt_one.trans_le D.one_le
  filter_upwards [hb,ae_restrict_mem measurableSet_Icc,
    mixed_top_ae ((le_add_right (le_add_right (le_add_right le_rfl))).trans linear),
    mixed_top_ae ((le_add_right (le_add_right (le_add_left le_rfl))).trans linear),
    mixed_top_ae ((le_add_right (le_add_left le_rfl)).trans linear),
    mixed_top_ae ((le_add_left le_rfl).trans linear),mixed_top_ae rest]
    with t hb ht l₁ l₂ l₃ l₄ l₅
  obtain ⟨w₁,w₂⟩ := weight_norms ht D.connection hB
  have hw : eLpNorm (fun x => P.firstWeight D.A B (t,x)) 3 (P.μ t) *
      eLpNorm (fun x => P.secondWeight D.A B (t,x)) 2 (P.μ t) * ENNReal.ofReal K ≤
        ENNReal.ofReal (cubicError K r) := by
    refine (mul_le_mul_left (mul_le_mul' (w₁.trans (add_le_add l₅ (mul_le_mul' l₁ l₃)))
      (w₂.trans (add_le_add l₂ l₄))) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity)
      (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),cubicError]
  have he := cubicError_nonneg D h₀
  exact ⟨null_dual ht hB (fun u w => hH₀ u w t) hb D.connection D.estimates hw he,
    cross_dual ht hB (fun u w => hH₀ u w t) hb D.connection D.estimates hw he⟩

omit hB hh [CompleteSpace X] [SeparableSpace X] in
/-- An array with a common bound of its entries on almost every leaf. -/
theorem array_time {κ : Type*} [Fintype κ] {Z : κ → Point 3 → ℝ}
    (hZ : ∀ a, ContinuousOn (Z a) (strip 0 S)) {N : ℝ → ℝ} (hN : ∀ t, 0 ≤ N t)
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ a, dualNorm (fun x => P.leaf (t,x))
      (fun x => Z a (t,x)) ≤ ENNReal.ofReal (N t)) :
    eLpNorm (P.arrayDual Z) 2 (volume.restrict (Icc 0 S)) ≤ ENNReal.ofReal (Fintype.card κ) *
      eLpNorm N 2 (volume.restrict (Icc 0 S)) := by
  refine le_of_le_of_eq (eLpNorm_mono_enorm_ae (g := fun t => (Fintype.card κ : ℝ) * N t) ?_)
    ((eLpNorm_const_smul (Fintype.card κ : ℝ) N 2 _).trans ?_)
  · filter_upwards [h,ae_restrict_mem measurableSet_Icc] with t h ht
    rw [enorm_eq_self,Real.enorm_eq_ofReal (mul_nonneg (Nat.cast_nonneg _) (hN t)),
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    refine (P.arrayDual_le_sum ht hZ).trans ((Finset.sum_le_sum fun a _ => h a).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · rw [Real.enorm_eq_ofReal (Nat.cast_nonneg _)]

omit hB hh in
/-- The norm in time of the common majorant. -/
theorem majorant_time (D : AtomData P K X) (h₀ : 0 < r) (h₁ : r ≤ 1)
    {H : Fin 3 × Fin 3 × Slot → Fin 3 × Fin 3 × Slot → ℝ → ℝ} (hm : ∀ u w, Measurable (H u w))
    {p : Fin 3 × Slot → ℝ} (hp : ∀ a, 0 ≤ p a) (budget : ∑ a, p a ≤ K * r)
    (hn : ∀ u w, eLpNorm (H u w) 2 (volume.restrict (Icc 0 S)) ≤
      ENNReal.ofReal (atomConstant K * (p u.2 * p w.2))) :
    eLpNorm (fun t => 243 * ∑ u, ∑ w, H u w t + 66 * cubicError K r) 2
      (volume.restrict (Icc 0 S)) ≤
        ENNReal.ofReal ((2187 * atomConstant K * K ^ 2 + 132 * K ^ 2 * (K + K ^ 2)) * r ^ 2) := by
  have hK : 0 < K := zero_lt_one.trans_le D.one_le
  have hC := atom_nonneg K
  have he := cubicError_nonneg D h₀
  have hmeas : Measurable fun t => ∑ u, ∑ w, H u w t :=
    Finset.measurable_fun_sum _ fun u _ => Finset.measurable_fun_sum _ fun w _ => hm u w
  have hq : ∑ u : Fin 3 × Fin 3 × Slot, p u.2 = 3 * ∑ a, p a := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have h₂ : eLpNorm (fun t => 243 * ∑ u, ∑ w, H u w t) 2 (volume.restrict (Icc 0 S)) ≤
      ENNReal.ofReal (243 * (atomConstant K * (3 * ∑ a, p a) ^ 2)) := by
    refine (eLpNorm_const_smul (243:ℝ) (fun t => ∑ u, ∑ w, H u w t) 2 _).trans_le ?_
    rw [Real.enorm_eq_ofReal (by norm_num),ENNReal.ofReal_mul (by norm_num),← hq]
    exact mul_le_mul_right (double_time (p := fun u : Fin 3 × Fin 3 × Slot => p u.2) hm hC
      (fun u => hp u.2) hn) _
  refine (eLpNorm_add_le (f := fun t => 243 * ∑ u, ∑ w, H u w t) (g := fun _ => 66 * cubicError K r)
    (hmeas.const_mul _).aestronglyMeasurable aestronglyMeasurable_const one_le_two).trans
      ((add_le_add h₂ (const_time P _)).trans ?_)
  rw [abs_of_nonneg (mul_nonneg (by norm_num) he),← ENNReal.ofReal_add
    (mul_nonneg (by norm_num) (mul_nonneg hC (sq_nonneg _))) (mul_nonneg (by norm_num) he)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₃ : (3 * ∑ a, p a) ^ 2 ≤ 9 * (K ^ 2 * r ^ 2) := by
    have := pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => hp a) budget 2
    nlinarith
  have h₄ : cubicError K r ≤ 2 * K ^ 2 * (K + K ^ 2) * r ^ 2 := by
    have h₅ : cubicError K r = 2 * K ^ 2 * (K + K ^ 2) * r ^ 2 * r := by rw [cubicError]; ring
    rw [h₅]
    exact mul_le_of_le_one_right (by positivity) h₁
  have h₅ := mul_le_mul_of_nonneg_left h₃ hC
  nlinarith

/-- The two quadratic arrays in the gradient dual. -/
theorem AtomData.quadratic_dual (h₀ : 0 < r) (h₁ : r ≤ 1)
    (budget : ∑ a, ∫ γ, D.budget (h a γ) ∂birthMeasure S ≤ K * r)
    (linear : P.mixed ⊤ 6 D.A + P.mixed ⊤ 2 (P.grad D.A) + P.mixed ⊤ 6 (P.grad B) +
      P.mixed ⊤ 2 (P.grad₂ B) ≤ ENNReal.ofReal (K * r))
    (rest : P.mixed ⊤ 3 (P.grad fun p => D.A p - P.curl B p) ≤ ENNReal.ofReal (K * r ^ 2)) :
    eLpNorm (P.arrayDual (P.nullArray D.A)) 2 (volume.restrict (Icc 0 S)) +
        eLpNorm (P.arrayDual (P.crossArray D.A)) 2 (volume.restrict (Icc 0 S)) ≤
      ENNReal.ofReal (3240 * (2187 * atomConstant K * K ^ 2 + 132 * K ^ 2 * (K + K ^ 2)) *
        r ^ 2) := by
  have hK : 0 < K := zero_lt_one.trans_le D.one_le
  have hC := atom_nonneg K
  obtain ⟨H,hm,hH₀,hn,hb⟩ := D.curl_majorants hB hh
  have hN (t : ℝ) : 0 ≤ 243 * ∑ u, ∑ w, H u w t + 66 * cubicError K r :=
    add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun w _ => hH₀ u w t)) (mul_nonneg (by norm_num) (cubicError_nonneg D h₀))
  have ha := D.entries_dual hB h₀ hH₀ hb linear rest
  obtain ⟨c₁,c₂⟩ := Product.quadratic_continuous (P := P) D.connection.smooth
  have hT := majorant_time D h₀ h₁ hm (p := fun a => ∫ γ, D.budget (h a γ) ∂birthMeasure S)
    (fun a => integral_nonneg fun γ => apply_nonneg D.budget _) budget hn
  refine (add_le_add (array_time c₁ hN (ha.mono fun _ h => h.1))
    (array_time c₂ hN (ha.mono fun _ h => h.2))).trans ?_
  rw [Product.card_arrays.1,Product.card_arrays.2,← add_mul,← ENNReal.ofReal_add
    (by positivity) (by positivity)]
  refine (mul_le_mul_right hT _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine congrArg _ ?_
  push_cast
  ring

/-- The mixed norms of A and dB. -/
theorem AtomData.linear_seven (h₀ : 0 < r)
    (budget : ∑ a, ∫ γ, D.budget (h a γ) ∂birthMeasure S ≤ K * r)
    (small : P.mixed 2 6 (fun p => D.A p - P.curl B p) +
      P.mixed 2 ⊤ (fun p => D.A p - P.curl B p) ≤ ENNReal.ofReal (K * r)) :
    P.mixed 2 7 D.A + P.mixed 2 7 (P.grad B) ≤
      ENNReal.ofReal ((163 * atomConstant K * K + K) * r) := by
  have hK : 0 < K := zero_lt_one.trans_le D.one_le
  have hC := atom_nonneg K
  have hp (a : Fin 3 × Slot) : 0 ≤ ∫ γ, D.budget (h a γ) ∂birthMeasure S :=
    integral_nonneg fun γ => apply_nonneg D.budget _
  have hc := (P.grad_smooth hB).continuousOn
  have hE := (D.connection.smooth.sub (Product.curl_smooth (P := P) hB)).continuousOn
  have hm {W : Type} [NormedAddCommGroup W] {f : Point 3 → W} (hf : ContinuousOn f (strip 0 S))
      {q : ℝ≥0∞} (h₁ : q ≠ 0) (h₂ : q ≠ ⊤) :
      AEMeasurable (P.sliceNorm q f) (volume.restrict (Icc 0 S)) :=
    P.sliceNorm_measurable (hf.aestronglyMeasurable (strip_measurable S)) h₁ h₂
  have hd : P.mixed 2 7 (P.grad B) ≤ ENNReal.ofReal (atomConstant K * (K * r)) := by
    refine (TimeNorms.sum_le (F := fun a => P.sliceNorm 7 (P.grad fun q => B q a))
      (fun a => P.sliceNorm_measurable ((P.grad_smooth (Product.entry_smooth hB
        a)).continuousOn.aestronglyMeasurable (strip_measurable S)) (by norm_num) (by norm_num))
          one_le_two ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t ht => ?_))).trans
        ((Finset.sum_le_sum fun a _ => (real_potential (Product.entry_smooth hB a)
          (Product.entry_smooth hB a) (hh a) (hh a)).1).trans ?_)
    · refine le_trans ?_ (eLpNorm_sum_le (f := fun a x => ‖P.grad (fun q => B q a) (t,x)‖)
        (fun a _ => (slice_continuous (P.grad_smooth (Product.entry_smooth hB a)).continuousOn
          ht).norm.aestronglyMeasurable) (by norm_num)) |>.trans_eq
            (Finset.sum_congr rfl fun a _ => eLpNorm_norm _)
      refine eLpNorm_mono fun x => ?_
      rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      exact Product.grad_le_sum hB ⟨ht,mem_univ x⟩
    · rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg hC (hp a),← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left budget hC)
  have h₇ : P.mixed 2 7 (fun p => D.A p - P.curl B p) ≤ ENNReal.ofReal (K * r) :=
    (TimeNorms.mono ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t ht =>
      slice_seven ht hE))).trans ((norm_max_le (P.sliceNorm_measurable (hE.aestronglyMeasurable
        (strip_measurable S)) (by norm_num) (by norm_num))).trans small)
  have hA : P.mixed 2 7 D.A ≤ ENNReal.ofReal (K * r) + ENNReal.ofReal 162 *
      P.mixed 2 7 (P.grad B) := by
    have h₁ := P.sliceNorm_measurable (hE.aestronglyMeasurable (strip_measurable S)) (r := 7)
      (by norm_num) (by norm_num)
    have h₂ := P.sliceNorm_measurable (hc.aestronglyMeasurable (strip_measurable S)) (r := 7)
      (by norm_num) (by norm_num)
    refine (TimeNorms.mono (G := fun t => P.sliceNorm 7 (fun p => D.A p - P.curl B p) t +
      ENNReal.ofReal 162 * P.sliceNorm 7 (P.grad B) t) ((ae_restrict_iff' measurableSet_Icc).mpr
        (.of_forall fun t ht => ?_))).trans ?_
    · have c₁ := slice_continuous hE ht
      have c₂ := slice_continuous (Product.curl_smooth (P := P) hB).continuousOn ht
      have hs : (fun x : Space => D.A (t,x)) =
          fun x => (D.A (t,x) - P.curl B (t,x)) + P.curl B (t,x) :=
        funext fun x => (sub_add_cancel _ _).symm
      rw [Product.sliceNorm,hs]
      refine (eLpNorm_add_le c₁.aestronglyMeasurable c₂.aestronglyMeasurable
        (by norm_num)).trans (add_le_add le_rfl ?_)
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x =>
        Product.curl_le hB ⟨ht,mem_univ x⟩) 7
    · refine (eLpNorm_add_le (h₁.aestronglyMeasurable)
        ((h₂.const_mul _).aestronglyMeasurable) one_le_two).trans (add_le_add h₇ ?_)
      exact (TimeNorms.const_mul h₂ two_ne_zero _).le
  calc P.mixed 2 7 D.A + P.mixed 2 7 (P.grad B)
      ≤ ENNReal.ofReal (K * r) + ENNReal.ofReal 162 * ENNReal.ofReal (atomConstant K * (K * r)) +
          ENNReal.ofReal (atomConstant K * (K * r)) :=
        add_le_add (hA.trans (add_le_add le_rfl (mul_le_mul_right hd _))) hd
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine congrArg _ ?_
      ring

/-- **Corollary `st:improve2B:fixed:connection`.** Let D be fixed-phase atom data with the constant
K and let A be its connection array of independent lowered entries. Let B be a smooth real array of
the same type, each entry with a birth representation, and `c_i = ∑ ε_{ijk} e_jB_k`. Suppose
`0 < r ≤ 1`, that the budgets of the entries have the sum at most `Kr`, that A in `L^∞_tL⁶`, dA in
`L^∞_tL²`, dB in `L^∞_tL⁶` and d²B in `L^∞_tL²` have the sum at most `Kr`, and that `E = A - c` has
`‖dE‖_{L^∞_tL³} ≤ Kr²` and `‖E‖_{L²_tL⁶} + ‖E‖_{L²_tL^∞} ≤ Kr`. Then the compact test suprema of the
array of all `Q_ij(a,a')` and of the array of all `∑ₗ (e_ma_l)(e_la'_k)` have the sum at most
`C_Kr²` in `L²(dt)`, and A and dB have the sum at most `C_Kr` in `L²_tL⁷`. The case `S = 0` of an
interval of length zero is included. -/
theorem fixed_connection (h₀ : 0 < r) (h₁ : r ≤ 1)
    (budget : ∑ a, ∫ γ, D.budget (h a γ) ∂birthMeasure S ≤ K * r)
    (linear : P.mixed ⊤ 6 D.A + P.mixed ⊤ 2 (P.grad D.A) + P.mixed ⊤ 6 (P.grad B) +
      P.mixed ⊤ 2 (P.grad₂ B) ≤ ENNReal.ofReal (K * r))
    (rest : P.mixed ⊤ 3 (P.grad fun p => D.A p - P.curl B p) ≤ ENNReal.ofReal (K * r ^ 2))
    (small : P.mixed 2 6 (fun p => D.A p - P.curl B p) +
      P.mixed 2 ⊤ (fun p => D.A p - P.curl B p) ≤ ENNReal.ofReal (K * r)) :
    eLpNorm (P.arrayDual (P.nullArray D.A)) 2 (volume.restrict (Icc 0 S)) +
        eLpNorm (P.arrayDual (P.crossArray D.A)) 2 (volume.restrict (Icc 0 S)) ≤
      ENNReal.ofReal (connectionConstant K * r ^ 2) ∧
    P.mixed 2 7 D.A + P.mixed 2 7 (P.grad B) ≤ ENNReal.ofReal (connectionConstant K * r) := by
  have hK : 0 < K := zero_lt_one.trans_le D.one_le
  have hC := atom_nonneg K
  refine ⟨(D.quadratic_dual hB hh h₀ h₁ budget linear rest).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg r))),(D.linear_seven hB hh h₀ budget small).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ h₀.le))⟩
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

end Result

end Curvature.ProductSlab.FixedPhase
