import Curvature.Connection.Equations.Commutator
import Curvature.ProductSlab.FirstEnergy
import Curvature.ProductSlab.OtherCommutator
import Curvature.ProductSlab.ScreenBound

/-!
# Real signed commutator bound

Lemma `st:fd156-1:commutator`. In `[□,e_i]φ + 2 a_i T²φ` the second derivatives occur in the
contractions `∑_j (A_j)_{λi} e_j(e_λ φ)`, which the multiplier condition bounds for each of the
four tests `e_λ φ`, and in the rotation term `∑ q_pi T(e_p φ)`. The remaining terms are of first
order and bounded in `Curvature.ProductSlab.OtherCommutator`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test connection)
open Connection (operatorComm sign)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Connection.Setting I g t) {f : M → ℝ} (p : M)

/-- The commutator `[□,e_i]f`. -/
def boxComm (f : M → ℝ) (i : Fin 3) (p : M) : ℝ := operatorComm C.box (fun h q => C.d h q i) f p

/-- The commutator without its second time derivative, `[□,e_i]f + 2 a_i T²f`. -/
def signedComm (f : M → ℝ) (i : Fin 3) (p : M) : ℝ :=
  boxComm C f i p + 2 * C.a i p * C.T (C.T f) p

/-- The length `|a T²f|`. -/
def lapseSecond (f : M → ℝ) (p : M) : ℝ := lapseLen C p * |C.T (C.T f) p|

theorem raised_entry (j : Fin 3) (l γ : Fin 4) :
    C.raisedA j.succ p l γ = sign l * connection C j.succ p l γ := by
  have h : sign l * sign l = 1 := Connection.sign_mul l
  change sign j.succ * C.A j.succ p l γ = sign l * (sign l * C.A j.succ p l γ)
  rw [Connection.sign_succ,one_mul,← mul_assoc,h,one_mul]

/-- The signed expansion of the commutator. -/
theorem signed_split (hv : C.metric.Vacuum) (hf : SmoothScalar I f) (i : Fin 3) :
    signedComm C f i p = 2 * ∑ l : Fin 4, sign l *
        ∑ j : Fin 3, connection C j.succ p l i.succ * C.d (Connection.D I (C.e l) f) p j -
      2 * ∑ m, C.q p m i * C.T (fun q => C.d f q m) p + otherTerm C f i p := by
  have h₁ : ∑ μ, ∑ l, C.raisedA μ p l i.succ * Connection.D I (C.e μ) (Connection.D I (C.e l) f) p =
      ∑ l, C.raisedA 0 p l i.succ * C.T (Connection.D I (C.e l) f) p +
        ∑ l : Fin 4, sign l * ∑ j : Fin 3, connection C j.succ p l i.succ *
          C.d (Connection.D I (C.e l) f) p j := by
    rw [Fin.sum_univ_succ,Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun l _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [raised_entry,mul_assoc]
    rfl
  have h₂ : ∑ l, C.raisedA 0 p l i.succ * C.T (Connection.D I (C.e l) f) p =
      -(C.a i p * C.T (C.T f) p) - ∑ m, C.q p m i * C.T (fun q => C.d f q m) p := by
    have hr (l : Fin 4) : C.raisedA 0 p l i.succ = -C.A 0 p l i.succ := by
      change sign 0 * C.A 0 p l i.succ = _
      rw [Connection.sign_zero,neg_one_mul]
    simp only [hr,neg_mul,Finset.sum_neg_distrib]
    rw [Fin.sum_univ_succ,(C.temporal_boost i p).1,neg_add,sub_eq_add_neg]
    rfl
  have h₃ : ∑ l, (C.Q p - C.squareA p) l i.succ * Connection.D I (C.e l) f p =
      otherTerm C f i p := by
    have ha : (fun q => C.A 0 q 0 i.succ) = C.a i := funext fun q => (C.temporal_boost i q).1
    have he (l : Fin 4) : (C.Q p - C.squareA p) l i.succ =
        -C.T (fun q => C.A 0 q l i.succ) p + quadraticMatrix C p l i.succ := by
      rw [C.box_frame_first,add_sub_assoc]
      rfl
    simp only [he,add_mul,Finset.sum_add_distrib,otherTerm]
    refine congrArg (· + _) ?_
    simp only [neg_mul,Finset.sum_neg_distrib]
    rw [Fin.sum_univ_succ,ha,neg_add,sub_eq_add_neg]
    rfl
  rw [signedComm,boxComm,C.box_frame hv hf,h₁,h₂,h₃]
  ring

theorem boxComm_continuous (hf : SmoothScalar I f) (i : Fin 3) : Continuous (boxComm C f i) :=
  (scalar_continuous (Atoms.smooth_box C (smooth_d C hf i))).sub
    (scalar_continuous (smooth_d C (Atoms.smooth_box C hf) i))

theorem second_time_continuous (hf : SmoothScalar I f) (i : Fin 3) :
    Continuous fun q => 2 * C.a i q * C.T (C.T f) q :=
  (continuous_const.mul (scalar_continuous (C.smooth_a i))).mul
    (scalar_continuous (smooth_T C (smooth_T C hf)))

theorem signedComm_continuous (hf : SmoothScalar I f) (i : Fin 3) :
    Continuous (signedComm C f i) :=
  (boxComm_continuous C hf i).add (second_time_continuous C hf i)

theorem lapseSecond_continuous (hf : SmoothScalar I f) : Continuous (lapseSecond C f) :=
  (lapseLen_continuous C).mul (scalar_continuous (smooth_T C (smooth_T C hf))).abs

/-- The rotation term of the commutator. -/
def rotationTerm (f : M → ℝ) (i : Fin 3) (p : M) : ℝ :=
  ∑ m, C.q p m i * C.T (fun q => C.d f q m) p

theorem rotationTerm_continuous (hf : SmoothScalar I f) (i : Fin 3) :
    Continuous (rotationTerm C f i) :=
  continuous_finsetSum _ fun m _ => (scalar_continuous (C.smooth_A 0 m.succ i.succ)).mul
    (scalar_continuous (smooth_T C (smooth_d C hf m)))

theorem otherTerm_continuous (hv : C.metric.Vacuum) (hf : SmoothScalar I f) (i : Fin 3) :
    Continuous (otherTerm C f i) := by
  have hc : Continuous fun q => ∑ l : Fin 4, sign l * ∑ j : Fin 3,
      connection C j.succ q l i.succ * C.d (Connection.D I (C.e l) f) q j :=
    continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (scalar_continuous (smooth_connection C j.succ l i.succ)).mul
        (scalar_continuous (smooth_d C (hf.directional (C.smooth l)) j)))
  have h : otherTerm C f i = fun q => signedComm C f i q - (2 * ∑ l : Fin 4, sign l * ∑ j : Fin 3,
      connection C j.succ q l i.succ * C.d (Connection.D I (C.e l) f) q j) +
        2 * rotationTerm C f i q := by
    funext q
    rw [signed_split C q hv hf i,rotationTerm]
    ring
  rw [h]
  exact ((signedComm_continuous C hf i).sub (hc.const_mul 2)).add
    ((rotationTerm_continuous C hf i).const_mul 2)

theorem rotationTerm_le (i : Fin 3) : |rotationTerm C f i p| ≤ temporalLen C p * mixedLen C f p :=
  (dot_le _ _).trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt
    (skew_column (rotation_skew C (C.e 0 p)) i)).trans (temporal_rotation_le C p))
      (Real.sqrt_nonneg _))

end Pointwise

/-- The threshold gives the numerical smallness conditions of the preceding lemmas. -/
theorem threshold {K η : ℝ} (hK : 1 ≤ K) (h : η ≤ η₀ K) : K * C₁ K * η ≤ 1/40 := by
  have hC : 0 < C₁ K := by unfold C₁; positivity
  have h₀ : 0 < 40 * K * C₁ K := by positivity
  have h₁ := mul_le_mul_of_nonneg_left h h₀.le
  rw [η₀,mul_inv_cancel₀ h₀.ne'] at h₁
  linarith

theorem threshold_small {K η : ℝ} (hK : 1 ≤ K) (h₀ : 0 ≤ η) (h : η ≤ η₀ K) :
    K * η ≤ 1/400000 ∧ η ≤ 1/400000 := by
  have h₁ := threshold hK h
  have h₂ : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have h₃ : 0 ≤ K * η := by positivity
  have h₄ : K * C₁ K * η = 10 ^ 4 * (K ^ 2 * (K * η)) := by unfold C₁; ring
  have h₅ : K * η ≤ K ^ 2 * (K * η) := le_mul_of_one_le_left h₃ h₂
  have h₆ : η ≤ K * η := le_mul_of_one_le_left h₀ hK
  constructor <;> linarith

namespace Data

variable {S : ℝ} {D : Data S} {W : Window S} {b β η K : ℝ} {f : W.J × Space → ℝ}

/-- The multiplier norm of a spatial frame derivative. -/
theorem multiplierNorm_d (f : W.J × Space → ℝ) (j : Fin 3) :
    D.multiplierNorm W (fun q => (D.setting W).d f q j) ≤ D.Y W f := by
  refine (add_comm _ _).trans_le (add_le_add (iSup_mono fun t => le_trans ?_ le_self_add)
    (iSup_mono fun H => le_trans ?_ le_self_add))
  · rw [Framed.secondNorm,herm_secondLen_real]
    refine eLpNorm_mono_real fun x => ?_
    rw [Real.norm_of_nonneg (gradLen_nonneg _ _ _)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j =>
      arraySq ((D.setting W).d (fun q => (D.setting W).d f q j) (t,x)))
      (fun _ _ => arraySq_nonneg _) (Finset.mem_univ j))
  · rw [H.herm_screen_real]
    exact eLpNorm_mono_real fun q =>
      abs_le_length (fun i => H.screen (fun q => (D.setting W).d f q i) q) j

/-- The multiplier norm of the normal derivative. -/
theorem multiplierNorm_T (hD : D.Sections W K) (hS : D.Sobolev W K) (hc : D.Coefficients W b)
    (hn : ∀ q, D.n W q ≤ 1) (hK : 1 ≤ K) (hb : b ≤ 1/8) (hf : Test A f) :
    D.multiplierNorm W ((D.setting W).T f) ≤ ENNReal.ofReal (6 * K ^ 2 + 1) * D.Y W f := by
  have h := screen_bound hD hS hc hn hK hf
  rw [ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_one,add_mul,one_mul]
  exact add_le_add (h.1.trans (h.2 hb)) (iSup_le fun t => le_add_self.trans (slices_le_Y f t))

/-- The volume norms of the rotation terms. -/
theorem rotation_total (hS : D.Sobolev W K) (hc : D.Coefficients W b) (hK : 1 ≤ K)
    (hn : ∀ q, D.n W q ≤ 1) (hs : 3 * K * b ≤ 1/2) (hf : Test A f) (i : Fin 3) :
    D.total W 2 (rotationTerm (D.setting W) f i) ≤
      ENNReal.ofReal (3/2 * b) * (D.Y W f + D.Z W f) := by
  have cq := temporalLen_continuous (D.setting W)
  have cm := mixedLen_continuous (D.setting W) hf.smooth
  have h₁ : (2:ℝ≥0∞)⁻¹ = ⊤⁻¹ + 2⁻¹ := by simp
  have h₂ (t) := (D.toFramed.norm_le_mixed W cm one_le_two t).trans (bracket hS hc hK hf).2.2.2
  refine (eLpNorm_mono_real fun q => rotationTerm_le (D.setting W) q i).trans
    ((D.total_product W hn cq cm two_ne_zero ENNReal.ofNat_ne_top le_top h₁ h₂).trans
      ((mul_le_mul' hc.times.1 (add_le_add (le_self_add (b := D.Z W f)) (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal hs) _))).trans_eq ?_))
  rw [← one_add_mul,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by norm_num),
    ← mul_assoc,← ENNReal.ofReal_mul hc.nonneg]
  congr 2
  ring

/-- The volume norm of one signed commutator. -/
theorem signed_total (hD : D.Sections W K) (hS : D.Sobolev W K) (hc : D.Coefficients W b)
    (hm : D.Multiplier W β) (hK : 1 ≤ K) (hn : ∀ q, D.n W q ≤ 1) (hb : b ≤ 1/8)
    (hs : 3 * K * b ≤ 1/2) (hf : Test A f) (i : Fin 3) :
    D.total W 2 (signedComm (D.setting W) f i) ≤
      2 * (ENNReal.ofReal β * (ENNReal.ofReal (6 * K ^ 2 + 4) * D.Y W f)) +
        2 * (ENNReal.ofReal (3/2 * b) * (D.Y W f + D.Z W f)) +
          D.total W 2 (otherTerm (D.setting W) f i) := by
  have ht (l : Fin 4) := (Atoms.test_derivative (D.setting W) hf l).1
  let X (l : Fin 4) (q : W.J × Space) : ℝ :=
    sign l * D.contraction W l i.succ (Connection.D A ((D.setting W).e l) f) q
  have cX (l : Fin 4) : Continuous (X l) :=
    continuous_const.mul (contraction_continuous (ht l).smooth l i.succ)
  have cs : Continuous fun q => ∑ l, X l q := continuous_finsetSum _ fun l _ => cX l
  have cr := rotationTerm_continuous (D.setting W) hf.smooth i
  have co := otherTerm_continuous (D.setting W) (D.setting_vacuum W) hf.smooth i
  have hX (l : Fin 4) : D.total W 2 (X l) ≤ ENNReal.ofReal β *
      D.multiplierNorm W (Connection.D A ((D.setting W).e l) f) := by
    refine le_trans (eLpNorm_mono fun q => ?_) (hm.bound l i.succ _ (ht l))
    have h : ‖sign l‖ = 1 := by unfold sign; split_ifs <;> simp
    exact (norm_mul _ _).trans_le ((congrArg (· * _) h).trans (one_mul _)).le
  have h₁ : D.total W 2 (fun q => ∑ l, X l q) ≤
      ENNReal.ofReal β * (ENNReal.ofReal (6 * K ^ 2 + 4) * D.Y W f) := by
    have h₀ : (fun q => ∑ l, X l q) = ∑ l, X l := by
      funext q
      rw [Finset.sum_apply]
    rw [h₀]
    refine (eLpNorm_sum_le (fun l _ => (cX l).aestronglyMeasurable) one_le_two).trans
      ((Finset.sum_le_sum fun l _ => hX l).trans ?_)
    rw [← Finset.mul_sum,Fin.sum_univ_succ]
    refine mul_le_mul_right ((add_le_add (multiplierNorm_T hD hS hc hn hK hb hf)
      (Finset.sum_le_sum fun j _ => multiplierNorm_d f j)).trans_eq ?_) _
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← add_mul]
    refine congrArg (· * _) ?_
    push_cast
    rw [← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_add (by positivity) (by norm_num)]
    congr 1
    ring
  have h₂ := rotation_total hS hc hK hn hs hf i
  have h₃ {u : W.J × Space → ℝ} : D.total W 2 (fun q => 2 * u q) = 2 * D.total W 2 u := by
    refine (eLpNorm_const_smul (2:ℝ) _ _ _).trans ?_
    rw [Real.enorm_of_nonneg zero_le_two,ENNReal.ofReal_ofNat]
    rfl
  have he : signedComm (D.setting W) f i = fun q => (2 * (∑ l, X l q) -
      2 * rotationTerm (D.setting W) f i q) + otherTerm (D.setting W) f i q :=
    funext fun q => signed_split (D.setting W) q (D.setting_vacuum W) hf.smooth i
  rw [he]
  refine (eLpNorm_add_le ((cs.const_mul 2).sub (cr.const_mul 2)).aestronglyMeasurable
    co.aestronglyMeasurable one_le_two).trans (add_le_add_left ((eLpNorm_sub_le
      (cs.const_mul 2).aestronglyMeasurable (cr.const_mul 2).aestronglyMeasurable
        one_le_two).trans (add_le_add ?_ ?_)) _)
  · exact h₃.trans_le (mul_le_mul_right h₁ _)
  · exact h₃.trans_le (mul_le_mul_right h₂ _)

/-- **Lemma** `st:fd156-1:commutator`. -/
theorem commutator (hD : D.Sections W K) (hS : D.Sobolev W K) (hc : D.Coefficients W b)
    (hm : D.Multiplier W β) (hK : 1 ≤ K) (hn : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1)
    (hη : max b β ≤ η) (h₀ : η ≤ η₀ K) (hf : Test A f) :
    ∑ i, D.total W 2 (signedComm (D.setting W) f i) ≤
        ENNReal.ofReal (200 * K ^ 2 * η) * (D.Y W f + D.Z W f) ∧
      ∑ i, D.total W 2 (boxComm (D.setting W) f i) ≤
        ENNReal.ofReal (200 * K ^ 2 * η) * (D.Y W f + D.Z W f) +
          6 * D.total W 2 (lapseSecond (D.setting W) f) := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hb₀ := hc.nonneg
  have hβ₀ := hm.nonneg
  have hbη : b ≤ η := (le_max_left _ _).trans hη
  have hβη : β ≤ η := (le_max_right _ _).trans hη
  have hη₀ : 0 ≤ η := hb₀.trans hbη
  obtain ⟨hs₁,hs₂⟩ := threshold_small hK hη₀ h₀
  have hs₃ : K * b ≤ K * η := mul_le_mul_of_nonneg_left hbη hK₀
  have hK₂ : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hK₃ : K ≤ K ^ 2 := by nlinarith
  have h₁ : ∑ i, D.total W 2 (signedComm (D.setting W) f i) ≤
      ENNReal.ofReal (200 * K ^ 2 * η) * (D.Y W f + D.Z W f) := by
    refine (Finset.sum_le_sum fun i _ => signed_total hD hS hc hm hK (fun q => (hn q).2)
      (by linarith) (by nlinarith) hf i).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h₂ := other_commutator hS hc hK (by linarith) hn hf
    have h₃ : ENNReal.ofReal β * (ENNReal.ofReal (6 * K ^ 2 + 4) * D.Y W f) ≤
        ENNReal.ofReal (10 * K ^ 2 * η) * (D.Y W f + D.Z W f) := by
      rw [← mul_assoc,← ENNReal.ofReal_mul hβ₀]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_self_add
      calc β * (6 * K ^ 2 + 4) ≤ η * (10 * K ^ 2) :=
            mul_le_mul hβη (by linarith) (by positivity) hη₀
        _ = _ := by ring
    have h₄ : ENNReal.ofReal (3/2 * b) * (D.Y W f + D.Z W f) ≤
        ENNReal.ofReal (3/2 * K ^ 2 * η) * (D.Y W f + D.Z W f) := by
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      calc 3/2 * b ≤ 3/2 * (1 * η) := by linarith
        _ ≤ 3/2 * (K ^ 2 * η) := by gcongr
        _ = _ := by ring
    have h₅ : ENNReal.ofReal (66 * K * b) * (D.Y W f + D.Z W f) ≤
        ENNReal.ofReal (66 * K ^ 2 * η) * (D.Y W f + D.Z W f) :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (by gcongr)) _
    refine (add_le_add (mul_le_mul_right (add_le_add (mul_le_mul_right h₃ 2)
      (mul_le_mul_right h₄ 2)) _) (h₂.trans h₅)).trans ?_
    set κ := D.Y W f + D.Z W f
    have h₆ : ENNReal.ofReal (200 * K ^ 2 * η) = 3 * (2 * ENNReal.ofReal (10 * K ^ 2 * η) +
        2 * ENNReal.ofReal (3/2 * K ^ 2 * η)) + ENNReal.ofReal (66 * K ^ 2 * η) +
          ENNReal.ofReal (65 * K ^ 2 * η) := by
      rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [h₆]
    push_cast
    calc _ ≤ 3 * (2 * (ENNReal.ofReal (10 * K ^ 2 * η) * κ) +
          2 * (ENNReal.ofReal (3/2 * K ^ 2 * η) * κ)) + ENNReal.ofReal (66 * K ^ 2 * η) * κ +
            ENNReal.ofReal (65 * K ^ 2 * η) * κ := le_self_add
      _ = _ := by ring
  refine ⟨h₁,?_⟩
  have h₂ (i : Fin 3) : D.total W 2 (boxComm (D.setting W) f i) ≤
      D.total W 2 (signedComm (D.setting W) f i) +
        2 * D.total W 2 (lapseSecond (D.setting W) f) := by
    have he : boxComm (D.setting W) f i = fun q => signedComm (D.setting W) f i q -
        2 * (D.setting W).a i q * (D.setting W).T ((D.setting W).T f) q := by
      funext q
      rw [signedComm]
      ring
    have hle : D.total W 2 (fun q => 2 * (D.setting W).a i q *
        (D.setting W).T ((D.setting W).T f) q) ≤
          2 * D.total W 2 (lapseSecond (D.setting W) f) := by
      refine le_trans (eLpNorm_mono_real (g := fun q => 2 * lapseSecond (D.setting W) f q)
        fun q => ?_) ((eLpNorm_const_smul (2:ℝ) _ _ _).trans_le ?_)
      · rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_two,mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (abs_le_length (fun i => (D.setting W).a i q) i) (abs_nonneg _)) zero_le_two
      · rw [Real.enorm_of_nonneg zero_le_two,ENNReal.ofReal_ofNat]
        exact le_rfl
    rw [he]
    exact (eLpNorm_sub_le (signedComm_continuous _ hf.smooth i).aestronglyMeasurable
      (second_time_continuous _ hf.smooth i).aestronglyMeasurable one_le_two).trans
        (add_le_add_right hle _)
  refine (Finset.sum_le_sum fun i _ => h₂ i).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine add_le_add h₁ (le_of_eq ?_)
  push_cast
  ring

end Data

end Curvature.ProductSlab
