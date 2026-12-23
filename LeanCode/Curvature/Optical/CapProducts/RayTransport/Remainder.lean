import Curvature.Optical.Buffer.Angular.ScalarIncrements
import Curvature.Optical.CapProducts.RayTransport.Faces

/-!
# The combined remainder on the own faces

For Lemma `st:fd136-5:transport-coefficients`. Let `M = 6Hc_*`. In the face norm the remainder
`𝓔_{J,k}` is at most `C E_J δ M^k(1+k)`: the gradient of J costs `E_J` and the increment `Hδ`, each
of the k tensor products costs `E_J M^{k-1}` and the bound `C_R η c_* δ` of `R_{ων}`, and
`c_* ≤ M`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation (normalGap normalIncrement transportRemainder)
open Aggregation.PhaseTransport (cx prodCov remainder)
open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Buffer Buffer.BufferSlab
open FixedFace (vsize_nonneg vsize_smul vsize_neg)
open PhaseSlab (size size_nonneg vsize)

/-- The constant `C_R` of the remainder. -/
def remConst (q : RayChoices) : ℝ := q.Hray * (q.H + 2*q.H^2 + q.H^2 * (1 + bMinus⁻¹) / 2)

theorem remConst_nonneg (q : RayChoices) : 0 ≤ remConst q := by
  have h1 := zero_le_one.trans q.one_le_Hray
  have h2 := zero_le_one.trans q.one_le_H
  have h3 := (inv_pos.mpr bMinus_pos).le
  unfold remConst
  positivity

section Tensor

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] (D : NormalSlab J E M)
    {p : ℝ × M}

/-- One covector of a power is replaced. -/
theorem size_update (hp : p.1 ∈ J.carrier) {k : ℕ} (α β : (ℝ × E) →L[ℝ] ℝ) (i : Fin k) :
    size D p (prodCov (Function.update (fun _ => α) i β)) =
      size D p (one β) * size D p (one α) ^ (k-1) := by
  rw [size_prodCov D hp]
  have h : (fun j => size D p (one (Function.update (fun _ => α) i β j))) =
      Function.update (fun _ => size D p (one α)) i (size D p (one β)) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne hj,Function.update_of_ne hj]
  rw [h,Finset.prod_update_of_mem (Finset.mem_univ i),Finset.prod_const,← Finset.erase_eq,
    Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]

end Tensor

variable {q : RayChoices} {S η : ℝ} (D : RayData q S η) {p : ℝ × Space} {θ : Sphere}

/-- The four own fields of the remainder. -/
def ownFields (θ : Sphere) : Fin 4 → ℝ × Space → ℝ :=
  ![fun p => D.formLength p (D.chi θ p - D.chi D.ν p),
    D.toOpticalSlab.gradLength fun q => Real.log (D.slab.n q),
    fun p => D.formLength p (D.second p),
    D.toOpticalSlab.gradLength fun q => D.b q θ]

theorem ownFields_continuous (θ : Sphere) (i : Fin 4) :
    ContinuousOn (ownFields D θ i) (region S) := by
  fin_cases i
  · exact D.shear_size_continuous D.frame θ D.ν
  · exact D.gradLength_continuous D.log_contDiff
  · exact D.second_length_continuous D.frame
  · exact D.gradLength_continuous (D.lapse_smoothOn θ)

theorem ownFields_nonneg (θ : Sphere) (i : Fin 4) (p : ℝ × Space) : 0 ≤ ownFields D θ i p := by
  fin_cases i
  · exact size_nonneg _ _
  · exact Real.sqrt_nonneg _
  · exact size_nonneg _ _
  · exact Real.sqrt_nonneg _

/-- The coefficients of the own fields. -/
def ownWeights : Fin 4 → ℝ :=
  ![√(2^D.j) * (q.H * D.δ), √(2^D.j) * (q.H * D.δ)^2, √(2^D.j) * (3/2 * (q.H * D.δ)^2),
    √(2^D.j) * (1/2 * (q.H * D.δ)^2 * bMinus⁻¹)]

theorem ownWeights_nonneg (i : Fin 4) : 0 ≤ ownWeights D i := by
  have h1 := FixedInput.H_pos q.toFixedChoices
  have h2 := δ_pos D.toFixedData
  have h3 := inv_pos.mpr bMinus_pos
  fin_cases i <;> simp only [ownWeights] <;> simp <;> positivity

/-- The majorant of the length of `R_{θν}`. -/
def ownBound (θ : Sphere) (p : ℝ × Space) : ℝ := ∑ i, ownWeights D i * ownFields D θ i p

theorem ownBound_nonneg (θ : Sphere) (p : ℝ × Space) : 0 ≤ ownBound D θ p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ownWeights_nonneg D i) (ownFields_nonneg D θ i p)

theorem ownBound_continuous (θ : Sphere) : ContinuousOn (ownBound D θ) (region S) :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (ownFields_continuous D θ i)

theorem gap_cap (hp : p ∈ region S) (hθ : θ ∈ D.cap) :
    vsize D.slab p (normalGap D.phase θ D.ν p) ≤ q.H * D.δ := by
  rw [gap_length D.toBufferSlab hp.1]
  exact (D.chord p.1 hp.1 p.2 θ D.ν).trans (mul_le_mul_of_nonneg_left (D.mem_cap.mp hθ)
    (FixedInput.H_pos q.toFixedChoices).le)

theorem remainder_vsize (hp : p ∈ region S) (hθ : θ ∈ D.cap) :
    vsize D.slab p (transportRemainder D.phase (2^D.j) θ D.ν p) ≤ ownBound D θ p := by
  refine (remainder_le D.toBufferSlab hp.1 θ D.ν (gap_cap D hp hθ)).trans ?_
  have hb : (D.b p θ)⁻¹ ≤ bMinus⁻¹ := inv_anti₀ bMinus_pos (D.b_bounds hp.1 p.2 θ).1
  have h1 : (D.b p θ)⁻¹ * D.toOpticalSlab.gradLength (fun q => D.b q θ) p ≤
      bMinus⁻¹ * D.toOpticalSlab.gradLength (fun q => D.b q θ) p :=
    mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
  have h2 : 0 ≤ 1/2 * (q.H * D.δ)^2 := by positivity
  rw [ownBound,Fin.sum_univ_four]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl h1) h2)) (Real.sqrt_nonneg _)).trans_eq ?_
  simp only [ownWeights,ownFields,Matrix.cons_val]
  ring

/-- The remainder in the own norm. -/
theorem ownBound_own (hθ : θ ∈ D.cap) :
    D.toOpticalSlab.ownNorm 2 θ (fun p => ‖ownBound D θ p‖ₑ) ≤
      ENNReal.ofReal (remConst q * η * (D.cs * D.δ)) := by
  have hη := D.η_mem.1.le
  have hH := zero_le_one.trans q.one_le_Hray
  have hδ := (δ_pos D.toFixedData).le
  have hc := D.cs_le
  have hle : D.δ ≤ q.cF := (δ_le D.toFixedData).trans hc.2.1
  have hsec : D.toOpticalSlab.ownNorm 2 θ (fun p =>
      ‖D.toOpticalSlab.gradLength (fun q => D.b q θ) p‖ₑ) ≤ ENNReal.ofReal (q.Hray*η) := by
    refine (PhaseSlab.OpticalSlab.ownNorm_le_secNorm D.S_le (by norm_num) (by norm_num) ?_).trans
      (D.b_section θ)
    exact ((D.gradLength_continuous (D.lapse_smoothOn θ)).restrict.measurable).enorm
  have h := own_combination D.toFixedInput (θ := θ) (f := ownFields D θ) (c := ownWeights D)
    (K := ![q.Hray*η*D.δ,q.Hray*η,q.Hray*η,q.Hray*η]) (ownFields_continuous D θ)
    (ownWeights_nonneg D) (fun i => by fin_cases i <;> simp <;> positivity) fun i => by
      fin_cases i
      · exact D.chi_increment θ D.ν D.δ (D.mem_cap.mp hθ) hle
      · exact D.lapse_own θ
      · exact D.second_own θ
      · exact hsec
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [Fin.sum_univ_four]
  simp only [ownWeights,Matrix.cons_val]
  rw [show D.cs = √(2^D.j) * D.δ from (scale_width D.toFixedData).symm,remConst]
  ring

variable {G : ℝ × Space → Sphere → ℝ} {K E : ℝ}

/-- The pointwise bound of the combined remainder. -/
theorem combined_le (hG : D.phase.JointFunction G) (hE : 0 ≤ K*E)
    (hb : ∀ p ∈ region S, ∀ θ, |G p θ| ≤ K*E) (k : ℕ) (hp : p ∈ region S) (hθ : θ ∈ D.cap) :
    size D.slab p (remainder (r := k) D.phase (2^D.j) D.ν G p θ) ≤
      q.H * D.δ * base D.toFixedData ^ k * D.toOpticalSlab.gradLength (fun p => G p θ) p +
        K*E * (k * base D.toFixedData ^ (k-1)) * ownBound D θ p := by
  have hp1 := hp.1
  obtain ⟨hn,hn'⟩ := D.lapse p.1 hp.1 p.2
  have hn0 : 0 ≤ D.slab.n p := by linarith
  have hH := FixedInput.H_pos q.toFixedChoices
  have hM := (base_pos D.toFixedData).le
  have hgap := gap_cap D hp hθ
  have hw : size D.slab p (one (Aggregation.PhaseTransport.slope D.phase (2^D.j) D.ν p θ)) ≤
      base D.toFixedData := by
    rw [Aggregation.PhaseTransport.slope,size_metric D.slab hp1,normalIncrement,
      vsize_smul D.slab hp1,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hgap (Real.sqrt_nonneg _)).trans ?_
    calc
      _ = q.H * (√(2^D.j) * D.δ) := by ring
      _ = q.H * D.cs := congrArg (q.H * ·) (scale_width D.toFixedData)
      _ ≤ 6 * (q.H * D.cs) := by nlinarith [mul_pos hH D.cs_mem.1]
      _ = _ := by rw [base]; ring
  have hw0 : 0 ≤ size D.slab p (one (Aggregation.PhaseTransport.slope D.phase (2^D.j) D.ν p θ)) :=
    size_nonneg _ _
  have h1 : |D.slab.n p * diff (Time.Domain.closedInterval D.pos) (fun q => G q θ) p
      (D.phase.N p D.ν - D.phase.N p θ)| ≤
        q.H * D.δ * D.toOpticalSlab.gradLength (fun p => G p θ) p := by
    have h2 : D.phase.N p D.ν - D.phase.N p θ = ((0:ℝ),D.N p D.ν - D.N p θ) :=
      Prod.ext (sub_zero _) rfl
    have h3 : vsize D.slab p (D.phase.N p D.ν - D.phase.N p θ) ≤ q.H * D.δ := by
      rw [← vsize_neg D.slab hp1,neg_sub]
      exact hgap
    rw [abs_mul,abs_of_nonneg hn0]
    refine (mul_le_of_le_one_left (abs_nonneg _) hn').trans ?_
    rw [h2] at h3 ⊢
    refine (slice_diff_le D.toBufferSlab hp1 (PhaseSlab.joint_slab hG (mem_univ θ)) _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
  rw [remainder]
  refine (PhaseSlab.size_add D.slab _ _).trans (add_le_add ?_ ?_)
  · rw [PhaseSlab.size_smul,size_prodCov D.slab hp1,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin]
    refine (mul_le_mul h1 (pow_le_pow_left₀ hw0 hw k) (pow_nonneg hw0 k) (mul_nonneg
      (mul_nonneg hH.le (δ_pos D.toFixedData).le) (Real.sqrt_nonneg _))).trans_eq ?_
    ring
  · rw [PhaseSlab.size_smul]
    have h2 : size D.slab p (∑ i : Fin k, prodCov (Function.update
        (fun _ => Aggregation.PhaseTransport.slope D.phase (2^D.j) D.ν p θ) i
          (D.slab.metric p (transportRemainder D.phase (2^D.j) θ D.ν p)))) ≤
        k * (base D.toFixedData ^ (k-1) * ownBound D θ p) := by
      refine (size_sum D.slab _ _).trans ?_
      calc
        _ ≤ ∑ _i : Fin k, base D.toFixedData ^ (k-1) * ownBound D θ p := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [size_update D.slab hp1,size_metric D.slab hp1,mul_comm]
          exact mul_le_mul (pow_le_pow_left₀ hw0 hw _) (remainder_vsize D hp hθ)
            (vsize_nonneg _ _) (pow_nonneg hM _)
        _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul (hb p hp θ) h2 (size_nonneg _ _) hE).trans_eq ?_
    ring

/-- The bound of the combined remainder in the own face norm. -/
theorem combined_face (hG : D.phase.JointFunction G) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hb : ∀ p ∈ region S, ∀ θ, |G p θ| ≤ K*E)
    (hg : ∀ θ, D.toOpticalSlab.ownNorm 2 θ (fun p =>
      ‖D.toOpticalSlab.gradLength (fun p => G p θ) p‖ₑ) ≤ ENNReal.ofReal (K*E)) (k : ℕ) :
    D.faceNorm (lengths D.toFixedData fun p θ =>
      cx (remainder (r := k) D.phase (2^D.j) D.ν G p θ)) ≤
        ENNReal.ofReal ((q.H + remConst q) * K * E * D.δ * (base D.toFixedData ^ k * (1+k))) := by
  have hKE := mul_nonneg hK hE
  have hH := FixedInput.H_pos q.toFixedChoices
  have hδ := (δ_pos D.toFixedData).le
  have hM := (base_pos D.toFixedData).le
  have hc := D.cs_mem.1.le
  have hR := remConst_nonneg q
  refine iSup₂_le fun θ hθ => ?_
  have hcont : ContinuousOn (D.toOpticalSlab.gradLength fun p => G p θ) (region S) :=
    D.gradLength_continuous (function_contDiff (PhaseSlab.joint_slab hG (mem_univ θ)))
  have h := own_combination D.toFixedInput (θ := θ)
    (f := ![D.toOpticalSlab.gradLength fun p => G p θ,ownBound D θ])
    (c := ![q.H * D.δ * base D.toFixedData ^ k,K*E * (k * base D.toFixedData ^ (k-1))])
    (K := ![K*E,remConst q * η * (D.cs * D.δ)])
    (fun i => by
      fin_cases i
      · exact hcont
      · exact ownBound_continuous D θ)
    (fun i => by fin_cases i <;> simp <;> positivity)
    (fun i => by
      have := D.η_mem.1.le
      fin_cases i <;> simp <;> positivity)
    (fun i => by
      fin_cases i
      · exact hg θ
      · exact ownBound_own D hθ)
  refine (ownNorm_mono D.toFixedData fun p hp => ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [lengths,size_cx D.slab hp.1,Fin.sum_univ_two,Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((combined_le D hG hKE hb k hp hθ).trans (le_abs_self _))
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val]
    have h1 : (k:ℝ) * base D.toFixedData ^ (k-1) * (η * D.cs) ≤ k * base D.toFixedData ^ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have h2 : η * D.cs ≤ base D.toFixedData := by
          refine (mul_le_of_le_one_left hc D.η_mem.2).trans ?_
          rw [base]
          nlinarith [q.one_le_H,D.cs_mem.1]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
        calc
          _ ≤ base D.toFixedData ^ (k-1) * base D.toFixedData :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hM _)
          _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hk]
    have h3 : 0 ≤ base D.toFixedData ^ k := pow_nonneg hM k
    have h4 : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    calc
      _ = q.H * (K * E * D.δ) * base D.toFixedData ^ k +
          remConst q * (K * E * D.δ) * (k * base D.toFixedData ^ (k-1) * (η * D.cs)) := by ring
      _ ≤ q.H * (K * E * D.δ) * (base D.toFixedData ^ k * (1+k)) +
          remConst q * (K * E * D.δ) * (base D.toFixedData ^ k * (1+k)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity))
        · nlinarith [mul_nonneg h3 h4]
        · nlinarith [mul_nonneg h3 h4]
      _ = _ := by ring

end Curvature.Optical.CapProducts
