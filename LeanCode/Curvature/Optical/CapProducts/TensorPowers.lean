import Curvature.Optical.Buffer.CapEstimates
import Curvature.Optical.CapProducts.Symbols

/-!
# Tensor powers on a fixed cap

Lemma `st:fd136-4:tensor`. The slice estimate for symbols with a comparison gives the bulk estimate,
since the slab has length at most one. The contraction of two slots has norm at most `√3` and gives
the estimate with the factor `|w|²`. On the unit normal and the frame vectors the integral of `du`
is expressed by the integrals of `b⁻¹` and `b⁻¹w`, which are the tensor powers of rank zero and one.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open AngularGeometry.NormalSlab (diff)
open Buffer Buffer.FixedData
open PhaseSlab (complexDu complexDu_apply du_joint du_continuous du_pair metric_slice size)
open TransportCap (power power_apply)

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η) {F : Finset ℝ} {t : ℝ}

/-! ### Norms of sums and multiples -/

section Norms

variable {H H' : ℝ × Space → ℝ≥0∞} {c : ℝ≥0∞}

theorem sliceNorm_multiple (ht : t ∈ Icc 0 S) (hc : c ≠ ⊤) (h : ∀ p ∈ region S, H p ≤ c * H' p) :
    D.sliceNorm t H ≤ c * D.sliceNorm t H' :=
  (sliceNorm_mono D ht h).trans (norm_multiple hc fun x => H' (t,x))

theorem bulkNorm_multiple (hc : c ≠ ⊤) (h : ∀ p ∈ region S, H p ≤ c * H' p) :
    D.bulkNorm H ≤ c * D.bulkNorm H' :=
  (bulkNorm_mono D h).trans (norm_multiple hc H')

end Norms

/-! ### The family of integrals and its estimates -/

/-- The integrals `a ↦ A_a g` for amplitudes with values in any complex normed space. -/
def family (g : D.Data) : CapFamily := fun _ _ _ a => D.op a g

/-- The bound `‖T(Gw^{⊗k})(t)‖_{2,t} + ‖T(Gw^{⊗k})‖_{L²(dV)} ≤ C E (6Hc_*)^k (1+k) N` for all
ranks k and all times, for a family T of integrals. -/
def PowerBound (T : CapFamily) (C E N : ℝ) (G : ℝ × Space → Sphere → ℝ) : Prop :=
  ∀ k : ℕ, ∀ t ∈ Icc 0 S,
    D.sliceNorm t (fun p => ‖T _ (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) p‖ₑ) +
      D.bulkNorm (fun p => ‖T _ (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) p‖ₑ) ≤
        ENNReal.ofReal (C * E * (6*q.H*D.cs)^k * (1+k) * N)

/-- The symbol `|w|² G`. -/
def squared (G : ℝ × Space → Sphere → ℝ) (p : ℝ × Space) (θ : Sphere) : ℝ :=
  D.slab.length p (D.w p θ)^2 * G p θ

variable {D}

/-- The tensor powers of the listed symbols are amplitudes. -/
theorem Symbol.tensor_amplitude {G : ℝ × Space → Sphere → ℝ} {E : ℝ} (h : Symbol D F G E)
    (k : ℕ) : D.Amplitude (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) := by
  obtain ⟨G₀,C⟩ := h.comparison
  exact power_amplitude D (w_measurable D) (Complex.measurable_ofReal.comp C.borel)
    (fun p hp θ hθ => (slope_cap D hp hθ).1)
    (fun p hp θ hθ => by rw [Complex.norm_real]; exact C.bound p hp θ hθ) k

/-- The contraction of the first two slots gives the factor `|w|²`. -/
theorem squared_contraction (G : ℝ × Space → Sphere → ℝ) (k : ℕ) {p : ℝ × Space}
    (hp : p ∈ region S) (θ : Sphere) : D.tensor k (fun p θ => ((squared D G p θ : ℝ) : ℂ)) p θ =
      contractPair k (D.tensor (k+2) (fun p θ => ((G p θ : ℝ) : ℂ)) p θ) := by
  rw [FixedData.tensor,FixedData.tensor,contractPair_power,D.components_norm hp.1,squared,
    Complex.ofReal_mul]

theorem Symbol.squared_amplitude {G : ℝ × Space → Sphere → ℝ} {E : ℝ} (h : Symbol D F G E)
    (k : ℕ) : D.Amplitude (D.tensor k fun p θ => ((squared D G p θ : ℝ) : ℂ)) := by
  have h1 := amplitude_map D (h.tensor_amplitude (k+2)) (contractPair k)
  refine ⟨?_,fun p hp => ?_⟩
  · refine (congrArg StronglyMeasurable (funext fun z : ↥(region S) × D.cap => ?_)).mpr h1.borel
    exact squared_contraction G k z.1.2 z.2
  · obtain ⟨C,hC⟩ := h1.bounded p hp
    exact ⟨C,fun θ hθ => (congrArg norm (squared_contraction G k hp θ)).trans_le (hC θ hθ)⟩

section Estimates

variable {G : ℝ × Space → Sphere → ℝ} {E : ℝ} (h : Symbol D F G E)
include h

/-- The slice and bulk estimates of a tensor power. -/
theorem Symbol.tensor_bounds (k : ℕ) (g : D.Data) :
    (∀ t ∈ Icc 0 S, D.sliceNorm t (fun p =>
      ‖D.op (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) g p‖ₑ) ≤ ENNReal.ofReal
        (tensorConst q (symbolConst q F) * (E * (6*q.H*D.cs)^k * (1+k)) * ‖g‖)) ∧
    D.bulkNorm (fun p => ‖D.op (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) g p‖ₑ) ≤ ENNReal.ofReal
        (tensorConst q (symbolConst q F) * (E * (6*q.H*D.cs)^k * (1+k)) * ‖g‖) := by
  obtain ⟨G₀,C⟩ := h.comparison
  have h1 : ∀ t ∈ Icc 0 S, D.sliceNorm t (fun p =>
      ‖D.op (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) g p‖ₑ) ≤ ENNReal.ofReal
        (tensorConst q (symbolConst q F) * (E * (6*q.H*D.cs)^k * (1+k)) * ‖g‖) := fun t ht => by
    rw [ENNReal.ofReal_mul' (norm_nonneg _),ofReal_norm]
    exact C.tensor_slice k g ht
  exact ⟨h1,bulk_le_slices D (h.tensor_amplitude k) g h1⟩

theorem Symbol.power_bound (g : D.Data) {C : ℝ} (hC : 2*tensorConst q (symbolConst q F) ≤ C) :
    PowerBound D (family D g) C E ‖g‖ G := fun k t ht => by
  obtain ⟨h1,h2⟩ := h.tensor_bounds k g
  have hE := h.size_nonneg
  have hH := FixedInput.H_pos q
  have hc := D.cs_mem.1
  have h3 : 0 ≤ tensorConst q (symbolConst q F) := by
    have h4 := (one_le_scalarConst q).trans' zero_le_one
    have h5 := (symbolConst_le q F).2.1.trans' zero_le_two
    have h6 := coareaConst_pos.le
    unfold tensorConst
    positivity
  refine (add_le_add (h1 t ht) h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = 2*tensorConst q (symbolConst q F) * (E * (6*q.H*D.cs)^k * (1+k) * ‖g‖) := by ring
    _ ≤ C * (E * (6*q.H*D.cs)^k * (1+k) * ‖g‖) := by gcongr
    _ = _ := by ring

/-- An additional factor `|w|²` costs `3√3(6Hc_*)²`. -/
theorem Symbol.squared_bound {C N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (g : D.Data)
    (hb : PowerBound D (family D g) C E N G) :
    PowerBound D (family D g) (3*√3*(6*q.H*D.cs)^2*C) E N (squared D G) := fun k t ht => by
  have hE := h.size_nonneg
  have hH := FixedInput.H_pos q
  have hc := D.cs_mem.1
  have h1 : ∀ p ∈ region S,
      ‖family D g _ (D.tensor k fun p θ => ((squared D G p θ : ℝ) : ℂ)) p‖ₑ ≤
        ENNReal.ofReal √3 *
          ‖family D g _ (D.tensor (k+2) fun p θ => ((G p θ : ℝ) : ℂ)) p‖ₑ := fun p hp => by
    have h2 : D.op (D.tensor k fun p θ => ((squared D G p θ : ℝ) : ℂ)) g p =
        contractPair k (D.op (D.tensor (k+2) fun p θ => ((G p θ : ℝ) : ℂ)) g p) :=
      op_map D (h.tensor_amplitude (k+2)) g hp _ fun θ _ => squared_contraction G k hp θ
    change ‖D.op _ g p‖ₑ ≤ _ * ‖D.op _ g p‖ₑ
    rw [h2,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (contractPair_norm k _)
  refine (add_le_add (sliceNorm_multiple D ht ENNReal.ofReal_ne_top h1)
    (bulkNorm_multiple D ENNReal.ofReal_ne_top h1)).trans ?_
  rw [← mul_add]
  refine (mul_le_mul_right (hb (k+2) t ht) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (1:ℝ) + ((k+2:ℕ):ℝ) ≤ 3*(1+k) := by
    push_cast
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  calc √3 * (C * E * (6*q.H*D.cs)^(k+2) * (1 + ((k+2:ℕ):ℝ)) * N) ≤
        √3 * (C * E * (6*q.H*D.cs)^(k+2) * (3*(1+k)) * N) := by gcongr
    _ = _ := by ring

end Estimates

/-! ### The differential of the phase -/

section Differential

variable (D)

theorem du_amplitude : D.Amplitude (complexDu D.phase) where
  borel := by
    have h1 : Continuous fun z : ↥(region S) × Sphere => complexDu D.phase z.1 z.2 :=
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 1 => ℝ × Space) ℝ ℂ
        Complex.ofRealCLM).continuous.comp (AngularGeometry.one.continuous.comp (du_joint D.phase))
    exact (h1.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).stronglyMeasurable
  bounded p hp := by
    have h1 : Continuous fun θ : Sphere => complexDu D.phase p θ :=
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 1 => ℝ × Space) ℝ ℂ
        Complex.ofRealCLM).continuous.comp
          (AngularGeometry.one.continuous.comp (du_continuous (P := D.phase) hp.1))
    exact D.spectral.cap_compact.exists_bound_of_continuousOn h1.continuousOn

variable {p : ℝ × Space} (hp : p ∈ region S)
include hp

/-- The observer length of a covector in the frame. -/
theorem size_one (A : (ℝ × Space) [×1]→L[ℝ] ℂ) : size D.slab p A ^ 2 =
    ‖A fun _ => D.slab.T p‖^2 + ∑ i, ‖A fun _ => ((0:ℝ),D.frame.E i p)‖^2 := by
  rw [← frameArray_norm D hp,EuclideanSpace.norm_sq_eq]
  have h1 : ∑ I : Fin 1 → Fin 4, ‖frameArray D p A I‖^2 =
      ∑ i : Fin 4, ‖A fun _ => D.frame.vec i p‖^2 := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun I => ?_
    have h2 : (fun i => D.frame.vec (I i) p) = fun _ => D.frame.vec (I 0) p :=
      funext fun i => by rw [Subsingleton.elim i 0]
    exact congrArg (fun m => ‖A m‖^2) h2
  rw [h1,Fin.sum_univ_succ]
  rfl

theorem du_time (θ : Sphere) : diff (Time.Domain.closedInterval D.pos) (D.phase.phase θ) p
    (D.slab.T p) = (D.b p θ)⁻¹ := by
  have hn := (D.slab.positive p.1 hp.1 p.2).ne'
  have hL : (D.phase.L p θ).1 = (D.slab.n p)⁻¹ := add_zero _
  rw [du_pair D.phase hp.1 (mem_univ θ),metric_slice,hL]
  have h1 : (D.slab.T p).2 = 0 := rfl
  have h2 : (D.slab.T p).1 = (D.slab.n p)⁻¹ := rfl
  rw [h1,h2,map_zero,add_zero]
  field_simp

theorem du_space (i : Fin 3) (θ : Sphere) :
    diff (Time.Domain.closedInterval D.pos) (D.phase.phase θ) p ((0:ℝ),D.frame.E i p) =
      -(coord D p i (D.N p D.ν) * (D.b p θ)⁻¹) -
        (√(2^D.j))⁻¹ * (D.components p (D.w p θ) i * (D.b p θ)⁻¹) := by
  have hb := (D.phase.b_pos hp.1 (mem_univ θ)).ne'
  have hΛ : √((2:ℝ)^D.j) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 := coord_normal D hp i θ
  have h2 : D.components p (D.w p θ) i =
      √(2^D.j) * (coord D p i (D.N p θ) - coord D p i (D.N p D.ν)) := by
    rw [components_coord,FixedData.w,map_smul,map_sub,smul_eq_mul]
  rw [h2,h1]
  field_simp
  ring

/-- The integral of `du` is bounded by the ones of `b⁻¹` and `b⁻¹w` at every point. -/
theorem du_pointwise (g : D.Data) : size D.slab p (D.op (complexDu D.phase) g p) ≤
    2*‖D.op (D.tensor 0 fun p θ => (((D.b p θ)⁻¹ : ℝ) : ℂ)) g p‖ +
      2*‖D.op (D.tensor 1 fun p θ => (((D.b p θ)⁻¹ : ℝ) : ℂ)) g p‖ := by
  have h0 := (Symbol.lapse (D := D) (F := ∅)).tensor_amplitude 0
  have h1 := (Symbol.lapse (D := D) (F := ∅)).tensor_amplitude 1
  have hd := du_amplitude D
  obtain ⟨X,hX⟩ : ∃ X, X = D.op (D.tensor 0 fun p θ => (((D.b p θ)⁻¹ : ℝ) : ℂ)) g p := ⟨_,rfl⟩
  obtain ⟨Y,hY⟩ : ∃ Y, Y = D.op (D.tensor 1 fun p θ => (((D.b p θ)⁻¹ : ℝ) : ℂ)) g p := ⟨_,rfl⟩
  let I₀ : Fin 0 → Fin 3 := Fin.elim0
  let π₀ : (PiLp 2 fun _ : Fin 0 → Fin 3 => ℂ) →L[ℂ] ℂ := PiLp.proj 2 (fun _ => ℂ) I₀
  let π₁ (i : Fin 3) : (PiLp 2 fun _ : Fin 1 → Fin 3 => ℂ) →L[ℂ] ℂ :=
    PiLp.proj 2 (fun _ => ℂ) fun _ => i
  have t0 (θ : Sphere) : π₀ (D.tensor 0 (fun p θ => (((D.b p θ)⁻¹ : ℝ) : ℂ)) p θ) =
      (((D.b p θ)⁻¹ : ℝ) : ℂ) :=
    D.tensor_zero (fun p θ => (((D.b p θ)⁻¹ : ℝ) : ℂ)) p θ I₀
  have t1 (i : Fin 3) (θ : Sphere) :
      π₁ i (D.tensor 1 (fun p θ => (((D.b p θ)⁻¹ : ℝ) : ℂ)) p θ) =
        ((D.components p (D.w p θ) i * (D.b p θ)⁻¹ : ℝ) : ℂ) := by
    change (((∏ _j : Fin 1, D.components p (D.w p θ) i : ℝ)) : ℂ) • (((D.b p θ)⁻¹ : ℝ) : ℂ) = _
    rw [Fin.prod_univ_one,smul_eq_mul,Complex.ofReal_mul]
  have e0 : D.op (complexDu D.phase) g p (fun _ => D.slab.T p) = π₀ X := by
    have h2 := op_map D hd g hp (Aggregation.Spectral.value fun _ : Fin 1 => D.slab.T p)
      (Z := fun p' θ => complexDu D.phase p θ fun _ => D.slab.T p) fun θ _ => rfl
    have h3 := op_map D h0 g hp π₀
      (Z := fun p' θ => complexDu D.phase p θ fun _ => D.slab.T p) fun θ _ => by
        rw [t0,complexDu_apply,du_time D hp]
    rw [hX,← h3,h2]
    rfl
  have e1 (i : Fin 3) : D.op (complexDu D.phase) g p (fun _ => ((0:ℝ),D.frame.E i p)) =
      -((coord D p i (D.N p D.ν) : ℝ) : ℂ) * π₀ X +
        -(((√(2^D.j))⁻¹ : ℝ) : ℂ) * π₁ i Y := by
    have h2 := op_map D hd g hp (Aggregation.Spectral.value fun _ : Fin 1 =>
      ((0:ℝ),D.frame.E i p)) (Z := fun p' θ => complexDu D.phase p θ fun _ =>
        ((0:ℝ),D.frame.E i p)) fun θ _ => rfl
    have h3 := op_combination D h0 h1 g hp
      ((-((coord D p i (D.N p D.ν) : ℝ) : ℂ)) • π₀) ((-(((√(2^D.j))⁻¹ : ℝ) : ℂ)) • π₁ i)
      (Z := fun p' θ => complexDu D.phase p θ fun _ => ((0:ℝ),D.frame.E i p)) fun θ _ => by
        rw [complexDu_apply,du_space D hp i θ,smul_apply,smul_apply,t0,t1,smul_eq_mul,
          smul_eq_mul]
        push_cast
        ring
    rw [h3] at h2
    rw [hX,hY]
    exact h2.symm
  have s0 : ‖π₀ X‖ = ‖X‖ := by
    have h2 : ‖X‖^2 = ‖π₀ X‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_unique]
      exact congrArg (fun I => ‖X I‖^2) (Subsingleton.elim _ _)
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2).symm
  have s1 : ∑ i, ‖π₁ i Y‖^2 = ‖Y‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun I => ?_).symm
    have h2 : I = fun _ => I 0 := funext fun i => by rw [Subsingleton.elim i 0]
    exact congrArg (fun J => ‖Y J‖^2) h2
  have s2 : ∑ i, coord D p i (D.N p D.ν)^2 = 1 := by
    rw [coord_sum D hp]
    exact PhaseSlab.normal_unit D.phase hp.1 (mem_univ _)
  have hΛ : (√((2:ℝ)^D.j))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (one_le_pow₀ one_le_two))
  have s3 (i : Fin 3) : ‖D.op (complexDu D.phase) g p (fun _ => ((0:ℝ),D.frame.E i p))‖^2 ≤
      2*(coord D p i (D.N p D.ν)^2 * ‖X‖^2) + 2*‖π₁ i Y‖^2 := by
    have h2 : ‖D.op (complexDu D.phase) g p (fun _ => ((0:ℝ),D.frame.E i p))‖ ≤
        |coord D p i (D.N p D.ν)| * ‖X‖ + ‖π₁ i Y‖ := by
      rw [e1 i]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul,norm_neg,Complex.norm_real,s0,Real.norm_eq_abs]
      · rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg _) hΛ
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    have h3 : coord D p i (D.N p D.ν)^2 * ‖X‖^2 = (|coord D p i (D.N p D.ν)| * ‖X‖)^2 := by
      rw [mul_pow,sq_abs]
    rw [h3]
    nlinarith [sq_nonneg (|coord D p i (D.N p D.ν)| * ‖X‖ - ‖π₁ i Y‖)]
  rw [← hX,← hY]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [size_one D hp,e0,s0]
  refine (add_le_add_right (Finset.sum_le_sum fun i _ => s3 i) _).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,s1,s2,one_mul]
  nlinarith [norm_nonneg X,norm_nonneg Y,mul_nonneg (norm_nonneg X) (norm_nonneg Y)]

end Differential

/-- The observer length of `A_{du}g` is bounded on every slice. -/
theorem du_slice_bound (D : FixedData q S η) (F : Finset ℝ) (g : D.Data) (ht : t ∈ Icc 0 S) :
    D.sliceNorm t (fun p => ENNReal.ofReal (size D.slab p (D.op (complexDu D.phase) g p))) ≤
      ENNReal.ofReal (8*tensorConst q (symbolConst q F) * ‖g‖) := by
  have hl := Symbol.lapse (D := D) (F := F)
  have a0 := hl.tensor_amplitude 0
  have a1 := hl.tensor_amplitude 1
  have h0 := (hl.tensor_bounds 0 g).1 t ht
  have h1 := (hl.tensor_bounds 1 g).1 t ht
  have hH := FixedInput.H_pos q
  have hc := D.cs_mem.1
  have h3 : 0 ≤ tensorConst q (symbolConst q F) := by
    have h4 := (one_le_scalarConst q).trans' zero_le_one
    have h5 := (symbolConst_le q F).2.1.trans' zero_le_two
    have h6 := coareaConst_pos.le
    unfold tensorConst
    positivity
  have m0 := (slice_measurable D a0 g ht).enorm.const_mul (ENNReal.ofReal 2)
  have m1 := (slice_measurable D a1 g ht).enorm.const_mul (ENNReal.ofReal 2)
  have h5 : D.sliceNorm t (fun p =>
      ENNReal.ofReal (size D.slab p (D.op (complexDu D.phase) g p))) ≤ D.sliceNorm t (fun p =>
        ENNReal.ofReal 2 * ‖D.op (D.tensor 0 fun p θ => (((D.b p θ)⁻¹ : ℝ) : ℂ)) g p‖ₑ +
          ENNReal.ofReal 2 *
            ‖D.op (D.tensor 1 fun p θ => (((D.b p θ)⁻¹ : ℝ) : ℂ)) g p‖ₑ) := by
    refine sliceNorm_mono D ht fun p hp => (ENNReal.ofReal_le_ofReal
      (du_pointwise D hp g)).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul zero_le_two,ofReal_norm,ofReal_norm]
  refine h5.trans ((eLpNorm_add_le m0.aestronglyMeasurable m1.aestronglyMeasurable
    one_le_two).trans ?_)
  refine (add_le_add ((norm_multiple ENNReal.ofReal_ne_top _).trans (mul_le_mul_right h0 _))
    ((norm_multiple ENNReal.ofReal_ne_top _).trans (mul_le_mul_right h1 _))).trans ?_
  rw [← ENNReal.ofReal_mul zero_le_two,← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : 6*q.H*D.cs ≤ 3/2 := by linarith [D.cs_le.2.2]
  have h7 : 0 ≤ tensorConst q (symbolConst q F) * ‖g‖ := by positivity
  have h8 := mul_le_mul_of_nonneg_left h6 h7
  norm_num only [pow_zero,pow_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  nlinarith

/-- Lemma `st:fd136-4:tensor`. The constant depends only on the fixed choices and the finite list F.
For every record and every unweighted datum the tensor powers of the listed symbols, which are
amplitudes, satisfy the slice and bulk bounds with the base `M = 6Hc_*`. The integral of `du` is
bounded on every slice, and an additional factor `|w|²` costs at most `3√3M²`. -/
theorem tensor_powers (q : FixedChoices) (F : Finset ℝ) : ∃ C₂ : ℝ, 1 ≤ C₂ ∧
    ∀ {S η : ℝ} (D : FixedData q S η) (g : D.Data),
      (∀ G E, Symbol D F G E → PowerBound D (family D g) C₂ E ‖g‖ G ∧
        PowerBound D (family D g) (3*√3*(6*q.H*D.cs)^2*C₂) E ‖g‖ (squared D G) ∧
        ∀ k, D.Amplitude (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) ∧
          D.Amplitude (D.tensor k fun p θ => ((squared D G p θ : ℝ) : ℂ))) ∧
      D.Amplitude (complexDu D.phase) ∧ ∀ t ∈ Icc 0 S,
        D.sliceNorm t (fun p => ENNReal.ofReal (size D.slab p (D.op (complexDu D.phase) g p))) ≤
          ENNReal.ofReal (C₂ * ‖g‖) := by
  have h1 : 1 ≤ tensorConst q (symbolConst q F) := by
    have h2 := one_le_scalarConst q
    have h3 : 1 ≤ symbolConst q F := one_le_two.trans (symbolConst_le q F).2.1
    have h4 := coareaConst_pos.le
    have h5 : 1 ≤ symbolConst q F^3 := one_le_pow₀ h3
    have h6 : 1 ≤ scalarConst q * symbolConst q F^3 := one_le_mul_of_one_le_of_one_le h2 h5
    have h7 : 0 ≤ coareaConst * symbolConst q F := by positivity
    rw [tensorConst]
    linarith
  refine ⟨8*tensorConst q (symbolConst q F),by linarith,fun {S η} D g => ⟨fun G E h => ?_,
    du_amplitude D,fun t ht => du_slice_bound D F g ht⟩⟩
  have h2 := h.power_bound g (C := 8*tensorConst q (symbolConst q F)) (by linarith)
  exact ⟨h2,h.squared_bound (by linarith) (norm_nonneg _) g h2,
    fun k => ⟨h.tensor_amplitude k,h.squared_amplitude k⟩⟩

end Curvature.Optical.CapProducts
