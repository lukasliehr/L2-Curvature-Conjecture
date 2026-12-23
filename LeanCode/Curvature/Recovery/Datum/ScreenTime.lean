import Curvature.Recovery.Datum.TimeRemainder

/-!
# The section derivative of an ordered time receiver

Lemma `st:fd178-1:screen-time`: `‖∇_P (d_J Tf)‖_{L²(H)} ≲ Z_j` for an entry `f` of `B` and a word
`J` of length `j ≤ m`. With `φ = d_J f` and `R_J = Tφ - d_J Tf` the pointwise estimate for
`∇_P (Tφ)` leaves the flux of `d^(j+1) B`, products of two factors in `L⁴(H)`, and `dR_J`. The face
products bound `R_J` in `L⁴(H)` and `dR_J` in `L²(H)`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.ForcingModel

open DivCurl (arrayNorm arrayNorm_nonneg)
open LapseWords (dW)
open Optical.FixedFace (Dominated)

variable {κ : ForcingConstants} {m : ℕ}

/-! ### The pointwise estimate -/

section Point

variable (x : ForcingModel.{u₁,u₂,u₃} κ m) (y : FaceLabel) {ι : Type*} [Fintype ι]

/-- The null setting of the levels of the phase `u_σ(·,ω)`. -/
theorem null : Coarea.NullSetting (V := Harmonic.X) x.I x.g x.P.long.domain x.t
    (fun _ => Harmonic.X) x.P.leaf (Coarea.oriented y.1.val fun q => x.Φ.u y.1 (q,y.2.1)) :=
  (x.Φ.signed (x.P.slab.temporal x.P.long) x.C.clock y.1 y.2.1).null

theorem section_length (U : x.M → ι → ℝ) : x.Φ.sectionLength y.1 y.2.1 U =
    fun p => arrayNorm (screenArray x.C (x.null y) U p) := by
  funext p
  rw [← screen_length]
  exact congrArg arrayNorm (funext fun b => by
    rw [x.Φ.sectionGradient_eq (x.P.slab.temporal x.P.long) x.C.clock])

omit [Fintype ι] in
theorem along_generator (U : x.M → ι → ℝ) :
    x.Φ.alongGenerator y.1 y.2.1 U = rayArray (x.null y) U := by
  funext p b
  have h := (x.Φ.fields (x.P.slab.temporal x.P.long) x.C.clock y.1 y.2.1 p).2
  exact congrArg (mvfderiv x.I (fun q => U q b) p) h.symm

/-- Both parts of the flux of `d^(j+1) B` are bounded by the energy. -/
theorem flux_le (j : ℕ) :
    eLpNorm (fun p => arrayNorm (rayArray (x.null y) (jet x.C (j + 1) x.B') p)) 2 (x.face y) ≤
      x.energy j ∧
    eLpNorm (fun p => arrayNorm (screenArray x.C (x.null y) (jet x.C (j + 1) x.B') p)) 2
      (x.face y) ≤ x.energy j := by
  have hy : y ∈ x.Φ.labels := x.datum.faces ▸ mem_univ y
  have h := (x.P.slab.faceFlux_le x.P.long x.K hy x.B j).trans
    (x.P.slab.sizeF_le x.P.long x.K x.B j)
  rw [FramedSlab.faceFlux,section_length,along_generator] at h
  exact ⟨le_add_self.trans h,le_self_add.trans h⟩

variable {j : ℕ} (w : Fin j → Fin 3)

omit [Fintype ι] in
/-- The derivatives of an entry of `d^j U` are entries of `d^(j+1) U`. -/
theorem next_entry (U : x.M → ι → ℝ) (b : ι) (a : Fin 3 × Unit) :
    (fun q => grad x.C (single (dW x.C (List.ofFn w) fun q => U q b)) q a) =
      fun q => jet x.C (j + 1) U q (Fin.cons a.1 w,b) := by
  funext q
  rw [jet_apply,List.ofFn_cons]
  rfl

omit [Fintype ι] in
theorem next_injective (b : ι) : Function.Injective fun a : Fin 3 × Unit =>
    ((Fin.cons a.1 w : Fin (j + 1) → Fin 3),b) := fun _ _ h =>
  Prod.ext (congrFun (congrArg Prod.fst h) 0) rfl

variable (b : Fin 3 × Fin 4 × Fin 4) (p : x.M)

/-- The lengths of the four parts of `d^h (A,A₀,TB,dB)`. -/
theorem parts_le (h : ℕ) : arrayNorm (jet x.C h x.A p) ≤ arrayNorm (jet x.C h x.factors p) ∧
    arrayNorm (jet x.C h x.A₀ p) ≤ arrayNorm (jet x.C h x.factors p) ∧
    arrayNorm (jet x.C h x.TB p) ≤ arrayNorm (jet x.C h x.factors p) ∧
    arrayNorm (jet x.C (h + 1) x.B' p) ≤ arrayNorm (jet x.C h x.factors p) := by
  have h₁ := (words_joined x.C (fun w : Fin h → Fin 3 => (List.ofFn w).map Fin.succ) x.A
    (joined x.A₀ (joined x.TB (grad x.C x.B'))) p).2
  have h₂ := (words_joined x.C (fun w : Fin h → Fin 3 => (List.ofFn w).map Fin.succ) x.A₀
    (joined x.TB (grad x.C x.B')) p).2
  have h₃ := (words_joined x.C (fun w : Fin h → Fin 3 => (List.ofFn w).map Fin.succ) x.TB
    (grad x.C x.B') p).2
  refine ⟨h₁.1,h₂.1.trans h₁.2,h₃.1.trans (h₂.2.trans h₁.2),?_⟩
  exact (jet_grad (C := x.C) x.B' h p).symm.trans_le (h₃.2.trans (h₂.2.trans h₁.2))

/-- The pointwise estimate `st:fm156-1:screen` at `φ = d_J f`, with `Tφ = d_J Tf + R_J`. -/
theorem screen_point :
    arrayNorm (screenArray x.C (x.null y)
      (single (dW x.C (List.ofFn w) (x.C.T fun q => x.B' q b))) p) ≤
    arrayNorm (rayArray (x.null y) (jet x.C (j + 1) x.B') p) +
      arrayNorm (screenArray x.C (x.null y) (jet x.C (j + 1) x.B') p) +
      5 * (arrayNorm (jet x.C 0 x.factors p) * arrayNorm (jet x.C j x.factors p)) +
      arrayNorm (jet x.C 0 x.factors p) * |x.timeRemainder (List.ofFn w) b p| +
      arrayNorm (grad x.C (single (x.timeRemainder (List.ofFn w) b)) p) := by
  let φ := dW x.C (List.ofFn w) fun q => x.B' q b
  let ψ := dW x.C (List.ofFn w) (x.C.T fun q => x.B' q b)
  let R := x.timeRemainder (List.ofFn w) b
  have hf : SmoothScalar x.I fun q => x.B' q b := x.smooth_B' b
  have hφ : SmoothScalar x.I φ := dW_smooth _ _ hf
  have hT : SmoothArray x.I (single (x.C.T φ)) := fun _ => hφ.directional (x.C.smooth 0)
  have hR : SmoothArray x.I (single R) := fun _ => x.timeRemainder_smooth _ b
  have he : single ψ = single (x.C.T φ) - single R := by
    funext q a
    exact (sub_sub_cancel (x.C.T φ q) (ψ q)).symm
  obtain ⟨hA,hA₀,-,-⟩ := x.parts_le p 0
  obtain ⟨-,-,hB,hdB⟩ := x.parts_le p j
  rw [jet_zero] at hA hA₀
  have h₁ : arrayNorm (rayArray (x.null y) (grad x.C (single φ)) p) ≤
      arrayNorm (rayArray (x.null y) (jet x.C (j + 1) x.B') p) := by
    refine le_of_eq_of_le (congrArg arrayNorm (funext fun a => ?_))
      (sub_length (next_injective w b) _)
    exact congrArg (fun f => mvfderiv x.I f p ((x.null y).L p)) (x.next_entry w x.B' b a)
  have h₂ : arrayNorm (screenArray x.C (x.null y) (grad x.C (single φ)) p) ≤
      arrayNorm (screenArray x.C (x.null y) (jet x.C (j + 1) x.B') p) := by
    refine le_of_eq_of_le (congrArg arrayNorm (funext fun a => ?_))
      (sub_length (Function.injective_id.prodMap (next_injective w b)) _)
    exact congrArg (fun f => x.C.d f p a.1 - x.g p ((x.null y).N p) (x.C.e a.1.succ p) *
      mvfderiv x.I f p ((x.null y).N p)) (x.next_entry w x.B' b a.2)
  have h₃ : arrayNorm (grad x.C (single φ) p) ≤ arrayNorm (jet x.C j x.factors p) := by
    refine le_trans (le_of_eq_of_le (congrArg arrayNorm (funext fun a => ?_))
      (sub_length (next_injective w b) _)) hdB
    exact congrFun (x.next_entry w x.B' b a) p
  have h₄ : |x.C.T φ p| ≤ arrayNorm (jet x.C j x.factors p) + |R p| := by
    have hψ : |ψ p| ≤ arrayNorm (jet x.C j x.TB p) := by
      have := word_le_jet x.C (List.ofFn w) x.TB p b
      rwa [List.length_ofFn] at this
    have ht : x.C.T φ p = ψ p + R p := (add_sub_cancel (ψ p) (x.C.T φ p)).symm
    rw [ht]
    exact (abs_add_le _ _).trans (add_le_add_left (hψ.trans hB) _)
  have h₅ := (screen_time x.C (x.null y) hφ p)
  have h₆ := screen_sub_le x.C (x.null y) hT hR p
  have h₇ := screen_le_grad x.C (x.null y) (single R) p
  have n₀ := arrayNorm_nonneg (jet x.C 0 x.factors p)
  have h₈ : arrayNorm (x.A₀ p) * |x.C.T φ p| ≤ arrayNorm (jet x.C 0 x.factors p) *
      (arrayNorm (jet x.C j x.factors p) + |R p|) := mul_le_mul hA₀ h₄ (abs_nonneg _) n₀
  have h₉ : (3 * arrayNorm (x.A p) + arrayNorm (x.A₀ p)) * arrayNorm (grad x.C (single φ) p) ≤
      4 * arrayNorm (jet x.C 0 x.factors p) * arrayNorm (jet x.C j x.factors p) :=
    mul_le_mul (by linarith) h₃ (arrayNorm_nonneg _) (by positivity)
  change arrayNorm (screenArray x.C (x.null y) (single ψ) p) ≤ _
  rw [he]
  linarith

end Point

/-! ### The bounds on the faces -/

set_option linter.checkUnivs false in
/-- The faces of all data, with a word of length `j` and the index of an entry of `B`. -/
abbrev Slot (κ : ForcingConstants) (m j : ℕ) : Type _ :=
  (ForcingModel.{u₁,u₂,u₃} κ m × FaceLabel) × (Fin j → Fin 3) × Fin 3 × Fin 4 × Fin 4

variable {j : ℕ}

/-- The remainder `R_J` in `L⁴(H)` and its derivatives in `L²(H)`. Both vanish at `j = 0`. -/
theorem remainder_rows (hj : j ≤ m) :
    ((fun z : Slot.{u₁,u₂,u₃} κ m j =>
      eLpNorm (z.1.1.timeRemainder (List.ofFn z.2.1) z.2.2) 4 (z.1.1.face z.1.2)) ≲
        fun z => ENNReal.ofReal z.1.1.η * z.1.1.H' j) ∧
    (fun z : Slot.{u₁,u₂,u₃} κ m j => z.1.1.faceNorm z.1.2 2
      (grad z.1.1.C (single (z.1.1.timeRemainder (List.ofFn z.2.1) z.2.2)))) ≲
        fun z => ENNReal.ofReal z.1.1.η * z.1.1.H' j := by
  obtain ⟨c,-,h⟩ := faceProducts_norm.{u₁,u₂,u₃} κ m
  let N := TimeWord.wordCount j * 2
  have key (x : ForcingModel.{u₁,u₂,u₃} κ m) (y : FaceLabel) {e K : ℕ} (he : e = 1 ∨ e = 2)
      (h₁ : (1:ℝ≥0∞) ≤ 4 / (e:ℝ≥0∞)) {F : x.M → ℝ}
      (hF : F ∈ lists (x.faceProducts (j + e)) (N * K) 1) : eLpNorm F (4 / (e:ℝ≥0∞)) (x.face y) ≤
        ENNReal.ofReal ((N * K : ℕ) * c) * (ENNReal.ofReal x.η * x.H' j) := by
    have hm (f) (hf : f ∈ x.faceProducts (j + e)) : AEStronglyMeasurable f (x.face y) :=
      (faceProducts_smooth hf).mdifferentiable.continuous.aestronglyMeasurable
    rcases Nat.eq_zero_or_pos j with h₀ | h₀
    · have hN : N * K = 0 := by simp [N,h₀,TimeWord.wordCount]
      have h' := lists_norm (a := ⊤) h₁ (fun f hf => ⟨hm f hf,le_top⟩) hF
      rw [hN,Nat.cast_zero,zero_mul] at h'
      exact h'.trans (zero_le)
    · refine (lists_norm h₁ (fun f hf => ⟨hm f hf,h x y j e f h₀ hj he hf⟩) hF).trans_eq ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      exact (mul_assoc _ _ _).symm
  have hl (z : Slot.{u₁,u₂,u₃} κ m j) : z.1.1.timeRemainder (List.ofFn z.2.1) z.2.2 ∈
      lists (z.1.1.faceProducts (j + 1)) N 1 := by
    have := z.1.1.timeRemainder_list (List.ofFn z.2.1) z.2.2
    rwa [List.length_ofFn] at this
  have e₁ : (4:ℝ≥0∞) / ((1:ℕ):ℝ≥0∞) = 4 := by simp
  have e₂ : (4:ℝ≥0∞) / ((2:ℕ):ℝ≥0∞) = 2 := by
    rw [Nat.cast_ofNat,show (4:ℝ≥0∞) = 2 * 2 by norm_num]
    exact ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
  constructor
  · refine .of_real ((N * 1 : ℕ) * c) fun z => ?_
    have := key z.1.1 z.1.2 (K := 1) (.inl rfl) (by rw [e₁]; norm_num)
      (by rw [mul_one]; exact hl z)
    rwa [e₁] at this
  · refine .of_real (Fintype.card (Fin 3 × Unit) * ((N * (j + 1) : ℕ) * c)) fun z => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_assoc]
    have hs : SmoothArray z.1.1.I (single (z.1.1.timeRemainder (List.ofFn z.2.1) z.2.2)) :=
      fun _ => z.1.1.timeRemainder_smooth _ _
    refine (z.1.1.faceNorm_le_entries z.1.2 (hs.grad (C := z.1.1.C)) one_le_two).trans
      (sum_entries_le fun a => ?_)
    have := key z.1.1 z.1.2 (.inr rfl) (by rw [e₂]; exact one_le_two) (lists_derive (hl z) a.1)
    rwa [e₂] at this

/-- `H₀ ≲ η` -/
theorem H_low : (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.H' 0) ≲
    fun x => ENNReal.ofReal x.η := by
  refine .of_real κ.low fun x => ?_
  rw [← ENNReal.ofReal_mul low_nonneg]
  refine le_trans ?_ x.datum.low
  refine (add_comm _ _).trans_le ((le_self_add).trans le_self_add)

/-- The triangle inequality for five functions. -/
theorem five_sum {M : Type*} [MeasurableSpace M] {μ : Measure M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f a₁ a₂ a₃ a₄ a₅ : M → ℝ} (h₁ : AEStronglyMeasurable a₁ μ) (h₂ : AEStronglyMeasurable a₂ μ)
    (h₃ : AEStronglyMeasurable a₃ μ) (h₄ : AEStronglyMeasurable a₄ μ)
    (h₅ : AEStronglyMeasurable a₅ μ) (h : ∀ x, ‖f x‖ ≤ a₁ x + a₂ x + a₃ x + a₄ x + a₅ x) :
    eLpNorm f p μ ≤
      eLpNorm a₁ p μ + eLpNorm a₂ p μ + eLpNorm a₃ p μ + eLpNorm a₄ p μ + eLpNorm a₅ p μ :=
  (eLpNorm_mono_real h).trans ((eLpNorm_add_le (((h₁.add h₂).add h₃).add h₄) h₅ hp).trans
    (add_le_add ((eLpNorm_add_le ((h₁.add h₂).add h₃) h₄ hp).trans (add_le_add
      ((eLpNorm_add_le (h₁.add h₂) h₃ hp).trans (add_le_add (eLpNorm_add_le h₁ h₂ hp) le_rfl))
        le_rfl)) le_rfl))

/-- The norm of a function with the pointwise bound of `screen_point`. -/
theorem five_norm {M : Type*} [MeasurableSpace M] {μ : Measure M} {f r s a b c d : M → ℝ}
    (hr : AEStronglyMeasurable r μ) (hs : AEStronglyMeasurable s μ)
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c μ) (hd : AEStronglyMeasurable d μ)
    (h : ∀ x, ‖f x‖ ≤ r x + s x + 5 * (a x * b x) + a x * |c x| + d x) :
    eLpNorm f 2 μ ≤ eLpNorm r 2 μ + eLpNorm s 2 μ +
      ENNReal.ofReal 5 * (eLpNorm a 4 μ * eLpNorm b 4 μ) + eLpNorm a 4 μ * eLpNorm c 4 μ +
        eLpNorm d 2 μ := by
  have e₁ : eLpNorm (fun x => 5 * (a x * b x)) 2 μ ≤
      ENNReal.ofReal 5 * (eLpNorm a 4 μ * eLpNorm b 4 μ) := by
    refine (eLpNorm_const_smul (5:ℝ) (fun x => a x * b x) 2 μ).trans_le ?_
    rw [Real.enorm_of_nonneg (by norm_num)]
    exact mul_le_mul_right (holder_four ha hb) _
  have e₂ : eLpNorm (fun x => a x * |c x|) 2 μ ≤ eLpNorm a 4 μ * eLpNorm c 4 μ :=
    (holder_four ha hc.norm).trans (mul_le_mul_right (eLpNorm_norm c).le _)
  exact (five_sum one_le_two hr hs ((ha.mul hb).const_mul 5) (ha.mul hc.norm) hd h).trans
    (add_le_add (add_le_add (add_le_add le_rfl e₁) e₂) le_rfl)

/-- The estimate on one face before the factors are bounded. -/
theorem screen_norm (x : ForcingModel.{u₁,u₂,u₃} κ m) (y : FaceLabel) (w : Fin j → Fin 3)
    (b : Fin 3 × Fin 4 × Fin 4) : x.faceNorm y 2 (screenArray x.C (x.null y)
      (single (dW x.C (List.ofFn w) (x.C.T fun q => x.B' q b)))) ≤
    x.energy j + x.energy j + ENNReal.ofReal 5 * (x.faceNorm y 4 (jet x.C 0 x.factors) *
      x.faceNorm y 4 (jet x.C j x.factors)) + x.faceNorm y 4 (jet x.C 0 x.factors) *
        eLpNorm (x.timeRemainder (List.ofFn w) b) 4 (x.face y) +
      x.faceNorm y 2 (grad x.C (single (x.timeRemainder (List.ofFn w) b))) := by
  have hB : SmoothArray x.I (jet x.C (j + 1) x.B') := x.smooth_B'.jet (j + 1)
  have hR : SmoothArray x.I (single (x.timeRemainder (List.ofFn w) b)) :=
    fun _ => x.timeRemainder_smooth _ _
  have h := five_norm (x.face_measurable y (rayArray_smooth (x.null y) hB))
    (x.face_measurable y (screenArray_smooth x.C (x.null y) hB))
    (x.face_measurable y (x.smooth_factors.jet (C := x.C) 0))
    (x.face_measurable y (x.smooth_factors.jet (C := x.C) j))
    (x.timeRemainder_smooth (List.ofFn w) b).mdifferentiable.continuous.aestronglyMeasurable
    (x.face_measurable y (hR.grad (C := x.C)))
    fun p => (Real.norm_of_nonneg (arrayNorm_nonneg (screenArray x.C (x.null y)
      (single (dW x.C (List.ofFn w) (x.C.T fun q => x.B' q b))) p))).trans_le
        (x.screen_point y w b p)
  exact h.trans (add_le_add (add_le_add (add_le_add
    (add_le_add (x.flux_le y j).1 (x.flux_le y j).2) le_rfl) le_rfl) le_rfl)

theorem eta_H_le_Z (x : ForcingModel.{u₁,u₂,u₃} κ m) : ENNReal.ofReal x.η * x.H' j ≤ x.Z j :=
  (mul_le_of_le_one_left' x.eta_le_one).trans le_add_self

/-- The bound for all entries of `B` and all words of length `j`. -/
theorem screen_time_row (hj : j ≤ m) : (fun z : Slot.{u₁,u₂,u₃} κ m j => z.1.1.faceNorm z.1.2 2
    (screenArray z.1.1.C (z.1.1.null z.1.2) (single
      (dW z.1.1.C (List.ofFn z.2.1) (z.1.1.C.T fun q => z.1.1.B' q z.2.2))))) ≲
        fun z => z.1.1.Z j := by
  have h₀ : (fun z : Slot.{u₁,u₂,u₃} κ m j => z.1.1.faceNorm z.1.2 4
      (jet z.1.1.C 0 z.1.1.factors)) ≲ fun z => ENNReal.ofReal z.1.1.η :=
    Dominated.trans ((factors_four (Nat.zero_le m)).comp Prod.fst)
      (H_low.comp fun z : Slot.{u₁,u₂,u₃} κ m j => z.1.1)
  have h₁ : (fun z : Slot.{u₁,u₂,u₃} κ m j => z.1.1.faceNorm z.1.2 4
      (jet z.1.1.C j z.1.1.factors)) ≲ fun z => z.1.1.H' j := (factors_four hj).comp Prod.fst
  have h₂ := (h₀.mul h₁).le_right fun z => z.1.1.eta_H_le_Z
  have h₃ := (h₀.mul (remainder_rows.{u₁,u₂,u₃} hj).1).le_right (w := fun z => z.1.1.Z j) fun z =>
    (mul_le_of_le_one_left' z.1.1.eta_le_one).trans z.1.1.eta_H_le_Z
  have h₄ := (remainder_rows.{u₁,u₂,u₃} (κ := κ) hj).2.le_right fun z => z.1.1.eta_H_le_Z
  have h₅ : (fun z : Slot.{u₁,u₂,u₃} κ m j => z.1.1.energy j) ≲ fun z => z.1.1.Z j :=
    .of_le fun z => le_self_add
  exact .le_of (fun z => z.1.1.screen_norm z.1.2 z.2.1 z.2.2)
    ((((h₅.add h₅).add (h₂.scale 5)).add h₃).add h₄)

/-- **Lemma** `st:fd178-1:screen-time`. One constant serves all data, all faces, all words `J` with
`|J| ≤ m` and all entries of `B`. -/
theorem screen_receiver (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (x : ForcingModel.{u₁,u₂,u₃} κ m) (y : FaceLabel) (J : List (Fin 3)) (l : Fin 3)
      (α β : Fin 4), J.length ≤ m →
        eLpNorm (x.Φ.sectionLength y.1 y.2.1
          (single (dW x.C J (x.C.T fun q => x.B.B l q α β)))) 2 (x.face y) ≤
            ENNReal.ofReal c * x.Z J.length := by
  have key (j : Fin (m + 1)) := (screen_time_row.{u₁,u₂,u₃} (κ := κ)
    (Nat.lt_succ_iff.mp j.isLt)).bound
  choose c _ h using key
  obtain ⟨c₀,hc₀⟩ := Finite.exists_le c
  refine ⟨max 1 c₀,le_max_left _ _,fun x y J l α β hJ => ?_⟩
  have h' := h ⟨J.length,Nat.lt_succ_of_le hJ⟩ ((x,y),J.get,(l,α,β))
  rw [section_length]
  simp only [List.ofFn_get] at h'
  exact h'.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((hc₀ _).trans (le_max_right _ _))) _)

end Curvature.Recovery.ForcingModel
