import Curvature.Optical.Buffer.RayMeasure
import Curvature.Optical.Buffer.SlotContraction
import Curvature.Optical.CapProducts.Tensors

/-!
# Arrays of components on a fixed cap

For Lemma `st:fd136-4:tensor`. A change of the vector in a tensor power is estimated slot by slot.
The integral of an array is computed component by component, so that its slice norm is at most the
root of the number of components times a common bound. Linear combinations of amplitudes with
coefficients depending only on the point pass to the integrals. A bound on all slices gives the
same bound in the bulk, since the slab has length at most one.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open Buffer Buffer.FixedData
open PhaseSlab (flatVolume sliceVolume)
open TransportCap (power power_apply power_norm)

/-! ### Tensor powers -/

section Powers

variable {k : ℕ}

private theorem split_norm (X : PiLp 2 fun _ : Fin (k+1) → Fin 3 => ℂ) :
    ‖X‖ = ‖(WithLp.toLp 2 fun i : Fin 3 => (WithLp.toLp 2 fun J : Fin k → Fin 3 =>
      X (Fin.cons i J) : PiLp 2 fun _ : Fin k → Fin 3 => ℂ) :
        PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin k → Fin 3 => ℂ)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [← Fintype.sum_prod_type' fun (i : Fin 3) (J : Fin k → Fin 3) => ‖X (Fin.cons i J)‖^2]
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ fun _ => rfl).symm

private theorem slot_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (a : Space)
    (P : E) : ‖(WithLp.toLp 2 fun i : Fin 3 => ((a i : ℝ) : ℂ) • P : PiLp 2 fun _ : Fin 3 => E)‖ =
      ‖a‖ * ‖P‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_pow]
  exact congrArg (· ^ 2) ((norm_smul _ _).trans (by rw [Complex.norm_real]))

/-- The change of a tensor power under a change of its vector, one slot at a time. -/
theorem power_difference {R : ℝ} {w w' : Space} (hw : ‖w‖ ≤ R) (hw' : ‖w'‖ ≤ R) (z : ℂ) :
    ∀ k : ℕ, ‖power k w z - power k w' z‖ ≤ k * R^(k-1) * (‖w - w'‖ * ‖z‖) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hw
  intro k
  induction k with
  | zero =>
    have h1 : power 0 w z = power 0 w' z := PiLp.ext fun I => by
      rw [power_apply,power_apply,Finset.univ_eq_empty,Finset.prod_empty,Finset.prod_empty]
    rw [h1,sub_self,norm_zero,Nat.cast_zero,zero_mul,zero_mul]
  | succ k ih =>
    have h1 : (WithLp.toLp 2 fun i : Fin 3 => (WithLp.toLp 2 fun J : Fin k → Fin 3 =>
        (power (k+1) w z - power (k+1) w' z) (Fin.cons i J) : PiLp 2 fun _ : Fin k → Fin 3 => ℂ) :
          PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin k → Fin 3 => ℂ) =
        (WithLp.toLp 2 fun i : Fin 3 => (((w-w') i : ℝ) : ℂ) • power k w z) +
          WithLp.toLp 2 fun i : Fin 3 => ((w' i : ℝ) : ℂ) • (power k w z - power k w' z) := by
      refine PiLp.ext fun i => PiLp.ext fun J => ?_
      simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,power_apply,Fin.prod_univ_succ,
        Fin.cons_zero,Fin.cons_succ,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_sub]
      ring
    rw [split_norm,h1]
    refine (norm_add_le _ _).trans ?_
    rw [slot_norm,slot_norm]
    have h2 : ‖power k w z‖ ≤ R^k * ‖z‖ := by
      rw [power_norm]
      gcongr
    calc ‖w-w'‖ * ‖power k w z‖ + ‖w'‖ * ‖power k w z - power k w' z‖ ≤
          ‖w-w'‖ * (R^k * ‖z‖) + R * (k * R^(k-1) * (‖w - w'‖ * ‖z‖)) := by gcongr
      _ = ((k+1:ℕ):ℝ) * R^(k+1-1) * (‖w-w'‖ * ‖z‖) := by
        rcases k with _ | k
        · simp
        · push_cast
          ring

end Powers

/-! ### Linear operations -/

section Operators

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η) {t : ℝ} {p : ℝ × Space}
    {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The integral depends only on the values of the amplitude on the cap. -/
theorem op_congr {G G' : ℝ × Space → Sphere → V} (g : D.Data)
    (h : ∀ θ ∈ D.cap, G p θ = G' p θ) : D.op G g p = D.op G' g p := by
  obtain ⟨f,H⟩ := D.spectral.exists_representative g
  rw [op,op,H.operator_eq,H.operator_eq]
  exact setIntegral_congr_fun D.spectral.cap_measurable fun θ hθ => by simp only [h θ hθ]

theorem amplitude_map {G : ℝ × Space → Sphere → V} (hG : D.Amplitude G) (L : V →L[ℂ] X) :
    D.Amplitude fun p θ => L (G p θ) where
  borel := L.continuous.comp_stronglyMeasurable hG.borel
  bounded p hp := by
    obtain ⟨C,hC⟩ := hG.bounded p hp
    exact ⟨‖L‖*C,fun θ hθ => (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC θ hθ) (norm_nonneg _))⟩

omit [NormedSpace ℂ V] in
theorem amplitude_add {G G' : ℝ × Space → Sphere → V} (hG : D.Amplitude G)
    (hG' : D.Amplitude G') : D.Amplitude fun p θ => G p θ + G' p θ where
  borel := hG.borel.add hG'.borel
  bounded p hp := by
    obtain ⟨C,hC⟩ := hG.bounded p hp
    obtain ⟨C',hC'⟩ := hG'.bounded p hp
    exact ⟨C+C',fun θ hθ => (norm_add_le _ _).trans (add_le_add (hC θ hθ) (hC' θ hθ))⟩

/-- Linear combinations of amplitudes at a point commute with the integral. -/
theorem op_combination [CompleteSpace V] [CompleteSpace W] [CompleteSpace X]
    {G : ℝ × Space → Sphere → V} {G' : ℝ × Space → Sphere → W} {Z : ℝ × Space → Sphere → X}
    (hG : D.Amplitude G) (hG' : D.Amplitude G') (g : D.Data) (hp : p ∈ region S)
    (L : V →L[ℂ] X) (L' : W →L[ℂ] X) (h : ∀ θ ∈ D.cap, Z p θ = L (G p θ) + L' (G' p θ)) :
    D.op Z g p = L (D.op G g p) + L' (D.op G' g p) := by
  obtain ⟨f,H⟩ := D.spectral.exists_representative g
  obtain ⟨i1,e1⟩ := D.op_eq hG H hp
  obtain ⟨i2,e2⟩ := D.op_eq hG' H hp
  have h1 := amplitude_add D (amplitude_map D hG L) (amplitude_map D hG' L')
  rw [op_congr D (G' := fun p θ => L (G p θ) + L' (G' p θ)) g h,(D.op_eq h1 H hp).2,e1,e2,
    ← L.integral_comp_comm i1,← L'.integral_comp_comm i2,
    ← integral_add (L.integrable_comp i1) (L'.integrable_comp i2)]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [smul_add,map_smul]

theorem op_map [CompleteSpace V] [CompleteSpace X] {G : ℝ × Space → Sphere → V}
    {Z : ℝ × Space → Sphere → X} (hG : D.Amplitude G) (g : D.Data) (hp : p ∈ region S)
    (L : V →L[ℂ] X) (h : ∀ θ ∈ D.cap, Z p θ = L (G p θ)) : D.op Z g p = L (D.op G g p) := by
  have h1 := op_combination D hG hG g hp L (0 : V →L[ℂ] X) (Z := Z) fun θ hθ => by
    rw [h θ hθ,zero_apply,add_zero]
  rwa [zero_apply,add_zero] at h1

end Operators

/-! ### Slice norms and bulk norms of arrays -/

section Arrays

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η) {t : ℝ}

/-- The square of the length of an array. -/
theorem array_sq {ι : Type*} [Fintype ι] (X : PiLp 2 fun _ : ι => ℂ) :
    ‖X‖ₑ ^ 2 = ∑ i, ‖X i‖ₑ ^ 2 := by
  have h1 (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),PiLp.norm_sq_eq_of_L2,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ => (h1 _).symm

theorem slice_measurable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] {G : ℝ × Space → Sphere → V}
    (hG : D.Amplitude G) (g : D.Data) (ht : t ∈ Icc 0 S) :
    Measurable fun x : Space => D.op G g (t,x) := by
  obtain ⟨-,h1,-⟩ := cap_coarea D hG
  exact ((h1 g).2 t ht).measurable

/-- The slice norm of the integral of an array is at most the root of the number of components
times a common bound for the integrals of the components. -/
theorem array_slice {ι : Type*} [Fintype ι] {G : ℝ × Space → Sphere → PiLp 2 fun _ : ι => ℂ}
    (hG : D.Amplitude G) (g : D.Data) (ht : t ∈ Icc 0 S) {B : ℝ≥0∞}
    (h : ∀ i, D.sliceNorm t (fun p => ‖D.op (fun p θ => G p θ i) g p‖ₑ) ≤ B) :
    D.sliceNorm t (fun p => ‖D.op G g p‖ₑ) ≤ ENNReal.ofReal √(Fintype.card ι) * B := by
  let L (i : ι) : (PiLp 2 fun _ : ι => ℂ) →L[ℂ] ℂ := PiLp.proj 2 (fun _ : ι => ℂ) i
  have h1 (i : ι) : D.Amplitude fun p θ => G p θ i := amplitude_map D hG (L i)
  have h2 (x : Space) : ‖D.op G g (t,x)‖ₑ ^ 2 =
      ∑ i, ‖D.op (fun p θ => G p θ i) g (t,x)‖ₑ ^ 2 := by
    rw [array_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [op_map D hG g (p := (t,x)) ⟨ht,mem_univ x⟩ (L i) (Z := fun p θ => G p θ i)
      fun θ _ => rfl]
    rfl
  refine norm_of_sq (Nat.cast_nonneg _) ?_
  rw [sliceNorm,lintegral_sq]
  simp only [h2]
  rw [lintegral_finsetSum _ fun i _ => ((slice_measurable D (h1 i) g ht).enorm.pow_const 2)]
  refine (Finset.sum_le_sum (g := fun _ => B^2) fun i _ => ?_).trans_eq ?_
  · rw [← lintegral_sq]
    exact pow_le_pow_left' (h i) 2
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_natCast]

/-- A bound for the slice norms at all times is a bound for the norm in the bulk. -/
theorem flat_le_slices {H : ℝ × Space → ℝ≥0∞} (hH : Measurable fun p : ↥(region S) => H p)
    {B : ℝ≥0∞} (h : ∀ t ∈ Icc 0 S, D.sliceNorm t H ≤ B) : D.flatNorm H ≤ B := by
  have hr : MeasurableSet (region S) := measurableSet_Icc.prod .univ
  have hF : Measurable ((region S).indicator H) := TransportCap.extend_measurable hr hH
  have h1 : ∀ p ∈ region S, H p = (region S).indicator H p :=
    fun p hp => (indicator_of_mem hp H).symm
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [flatNorm_congr D h1,flatNorm,lintegral_sq,
    PhaseSlab.lintegral_flatVolume D.slab (hF.pow_const 2)]
  calc ∫⁻ t in Icc 0 S, ∫⁻ x, (region S).indicator H (t,x) ^ 2 ∂sliceVolume D.slab t ≤
        ∫⁻ _ in Icc 0 S, B^2 := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        rw [← lintegral_sq fun x => (region S).indicator H (t,x)]
        exact pow_le_pow_left' ((sliceNorm_congr D ht h1).symm.trans_le (h t ht)) 2
    _ = B^2 * ENNReal.ofReal S := by rw [setLIntegral_const,Real.volume_Icc,sub_zero]
    _ ≤ B^2 := mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr D.S_le)

theorem bulk_le_slices {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] {G : ℝ × Space → Sphere → V}
    (hG : D.Amplitude G) (g : D.Data) {B : ℝ≥0∞}
    (h : ∀ t ∈ Icc 0 S, D.sliceNorm t (fun p => ‖D.op G g p‖ₑ) ≤ B) :
    D.bulkNorm (fun p => ‖D.op G g p‖ₑ) ≤ B :=
  (bulk_le_flat D _).trans (flat_le_slices D (op_measurable D hG g).enorm h)

end Arrays

end Curvature.Optical.CapProducts
