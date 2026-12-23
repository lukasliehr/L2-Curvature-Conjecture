import Curvature.ProductSlab.Transport
import Curvature.ProductSlab.WeightedSplitting

/-!
# Real energy with gradient forcing

Lemma `st:fd156-1:preliminary`. The first energy bound is applied to the frame derivatives `e_i φ`
with source `e_i F + [□,e_i]φ`. The signed commutator bound, the weighted splitting and the
bracket lemma estimate the source and the data. The terms with the factor `η_*` are absorbed
after the transport lemma, since Y and Z are finite.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Algebra

theorem finite_real {x : ℝ≥0∞} (h : x ≠ ⊤) : ∃ y : ℝ, 0 ≤ y ∧ x = ENNReal.ofReal y :=
  ⟨x.toReal,ENNReal.toReal_nonneg,(ENNReal.ofReal_toReal h).symm⟩

variable {y z z₀ d B : ℝ≥0∞} {K b η : ℝ}

/-- The constants of the preliminary estimate. -/
theorem preliminary_constant (hK : 1 ≤ K) (hb₀ : 0 ≤ b) (hbη : b ≤ η) (hη : K * η ≤ 1/2)
    (fy : y ≠ ⊤) (fz : z ≠ ⊤) (f₀ : z₀ ≠ ⊤) (fd : d ≠ ⊤) (fB : B ≠ ⊤)
    (h : y ≤ 24 * ((6 * d + ENNReal.ofReal (9 * K * b) * (d + z₀)) + (3 * B +
      ENNReal.ofReal (√2 * (200 * K ^ 2 * η)) * (y + z) +
        6 * (ENNReal.ofReal (4 * b) * y + ENNReal.ofReal (b * K) * B))) +
          ENNReal.ofReal (3 * K * b) * (y + z)) :
    y ≤ ENNReal.ofReal (C₁ K) * (d + B + ENNReal.ofReal η * (y + z + z₀)) := by
  obtain ⟨y,hy,rfl⟩ := finite_real fy
  obtain ⟨z,hz,rfl⟩ := finite_real fz
  obtain ⟨z₀,hz₀,rfl⟩ := finite_real f₀
  obtain ⟨d,hd,rfl⟩ := finite_real fd
  obtain ⟨B,hB,rfl⟩ := finite_real fB
  have hη₀ : 0 ≤ η := hb₀.trans hbη
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  unfold C₁
  have h2 : (24:ℝ≥0∞) = ENNReal.ofReal 24 := (ENNReal.ofReal_ofNat 24).symm
  have h6 : (6:ℝ≥0∞) = ENNReal.ofReal 6 := (ENNReal.ofReal_ofNat 6).symm
  have h3 : (3:ℝ≥0∞) = ENNReal.ofReal 3 := (ENNReal.ofReal_ofNat 3).symm
  rw [h2,h6,h3] at h
  simp (discharger := positivity) only [← ENNReal.ofReal_mul,← ENNReal.ofReal_add] at h ⊢
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hK₂ : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hKb : K * b ≤ K * η := mul_le_mul_of_nonneg_left hbη hK₀
  have hKη : K * η ≤ K ^ 2 * η := mul_le_mul_of_nonneg_right (by nlinarith) hη₀
  have hbK : b ≤ K ^ 2 * η := hbη.trans (le_mul_of_one_le_left hη₀ hK₂)
  have h₂ : √2 ≤ 3/2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have e₁ : K * b * d ≤ 1/2 * d := mul_le_mul_of_nonneg_right (hKb.trans hη) hd
  have e₂ : K * b * z₀ ≤ K ^ 2 * η * z₀ := mul_le_mul_of_nonneg_right (hKb.trans hKη) hz₀
  have e₃ : K * b * B ≤ 1/2 * B := mul_le_mul_of_nonneg_right (hKb.trans hη) hB
  have e₄ : √2 * (K ^ 2 * η * (y + z)) ≤ 3/2 * (K ^ 2 * η * (y + z)) :=
    mul_le_mul_of_nonneg_right h₂ (by positivity)
  have e₅ : b * y ≤ K ^ 2 * η * y := mul_le_mul_of_nonneg_right hbK hy
  have e₆ : K * b * (y + z) ≤ K ^ 2 * η * (y + z) :=
    mul_le_mul_of_nonneg_right (hKb.trans hKη) (by positivity)
  have e₇ : d ≤ K ^ 2 * d := le_mul_of_one_le_left hd hK₂
  have e₈ : B ≤ K ^ 2 * B := le_mul_of_one_le_left hB hK₂
  have e₉ : 0 ≤ K ^ 2 * η * z := by positivity
  have e₀ : 0 ≤ K ^ 2 * η * y := by positivity
  have e₁₀ : 0 ≤ K ^ 2 * η * z₀ := by positivity
  linarith

/-- The absorption after the transport bound. -/
theorem preliminary_absorb (hK : 1 ≤ K) (hη₀ : 0 ≤ η) (hη : K * C₁ K * η ≤ 1/40)
    (fy : y ≠ ⊤) (fz : z ≠ ⊤) (f₀ : z₀ ≠ ⊤) (fd : d ≠ ⊤) (fB : B ≠ ⊤)
    (h : y ≤ ENNReal.ofReal (C₁ K) * (d + B + ENNReal.ofReal η * (y + z + z₀)))
    (ht : z ≤ 2 * z₀ + 3 * y) :
    y ≤ ENNReal.ofReal (6 * C₁ K) * (d + B + ENNReal.ofReal η * z₀) ∧
      z ≤ ENNReal.ofReal (20 * C₁ K) * (z₀ + d + B) := by
  obtain ⟨y,hy,rfl⟩ := finite_real fy
  obtain ⟨z,hz,rfl⟩ := finite_real fz
  obtain ⟨z₀,hz₀,rfl⟩ := finite_real f₀
  obtain ⟨d,hd,rfl⟩ := finite_real fd
  obtain ⟨B,hB,rfl⟩ := finite_real fB
  have hC : 1 ≤ C₁ K := by
    have := one_le_pow₀ (n := 2) hK
    unfold C₁
    linarith
  have hC₀ : 0 ≤ C₁ K := zero_le_one.trans hC
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  have h3 : (3:ℝ≥0∞) = ENNReal.ofReal 3 := (ENNReal.ofReal_ofNat 3).symm
  rw [h2,h3] at ht
  simp (discharger := positivity) only [← ENNReal.ofReal_mul,← ENNReal.ofReal_add] at h ht ⊢
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h ht
  have hCη : C₁ K * η ≤ 1/40 := (le_mul_of_one_le_left (by positivity) hK).trans
    ((mul_assoc _ _ _).symm.trans_le hη)
  have e₁ : C₁ K * η * (y + z) ≤ C₁ K * η * (4 * y + 2 * z₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e₂ : C₁ K * η * y ≤ 1/40 * y := mul_le_mul_of_nonneg_right hCη hy
  have e₃ : 0 ≤ C₁ K * η * z₀ := by positivity
  have e₄ : 0 ≤ C₁ K * d := by positivity
  have e₅ : 0 ≤ C₁ K * B := by positivity
  have e₆ : C₁ K * η * z₀ ≤ 1/40 * z₀ := mul_le_mul_of_nonneg_right hCη hz₀
  have e₇ : z₀ ≤ C₁ K * z₀ := le_mul_of_one_le_left hz₀ hC
  have h₁ : y ≤ 6 * C₁ K * (d + B + η * z₀) := by linarith
  exact ⟨ENNReal.ofReal_le_ofReal h₁,ENNReal.ofReal_le_ofReal (by linarith)⟩

end Algebra

namespace Framed

variable {S : ℝ} {D : Framed S} {W : Window S} {b K : ℝ} {f : W.J × Space → ℝ}

/-- The triangle inequality for mixed norms of a dominated scalar. -/
theorem mixed_add {P p : ℝ≥0∞} (hP : 1 ≤ P) (hp : 1 ≤ p) {u v w : W.J × Space → ℝ}
    (hv : Continuous v) (hw : Continuous w) (h : ∀ z, |u z| ≤ v z + w z) :
    D.mixed W P p u ≤ D.mixed W P p v + D.mixed W P p w := by
  refine (timeNorm_mono fun t => ?_).trans (timeNorm_add (D.slice_sup W hv hp).1
    (D.slice_sup W hw hp).1 hP)
  exact (eLpNorm_norm _).symm.trans_le (slice_add (u := fun z => |u z|) hp hv hw
    (fun z => abs_nonneg _) h t)

theorem mixed_const_mul {P p : ℝ≥0∞} (h₀ : P ≠ 0) (h₁ : P ≠ ⊤) (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c)
    {u : W.J × Space → ℝ} (hu : Continuous u) :
    D.mixed W P p (fun q => c * u q) = ENNReal.ofReal c * D.mixed W P p u := by
  rw [mul_comm,Framed.mixed,Framed.mixed,← timeNorm_mul (D.slice_sup W hu hp).1 h₀ h₁]
  exact congrArg _ (funext fun t => (norm_const_mul hc p u t).trans (mul_comm _ _))

/-- The data of the frame derivatives at a cap. -/
theorem cap_data {D : Data S} (hS : D.Sobolev W K) (hc : D.Coefficients W b) (hK : 1 ≤ K)
    (hb : K * b ≤ 1/2) (hf : Test A f) (s : W.J) :
    ∑ i : Fin 3, (D.norm W 2 (gradLen (D.setting W) fun q => (D.setting W).d f q i) s +
      D.norm W 2 (timeLen (D.setting W) fun q => (D.setting W).d f q i) s) ≤
        6 * D.D₂ W f s + ENNReal.ofReal (9 * K * b) * (D.D₂ W f s + D.Z₀ W f s) := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hb₀ := hc.nonneg
  have h₁ (i : Fin 3) : D.norm W 2 (gradLen (D.setting W) fun q => (D.setting W).d f q i) s ≤
      2 * D.norm W 2 (hessLen (D.setting W) f) s := by
    refine le_trans (eLpNorm_mono_real fun x => ?_) (hessian_bounds hf.smooth (test_slice hf s)
      hS hc hb).2.1
    rw [Real.norm_of_nonneg (gradLen_nonneg _ _ _)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j =>
      arraySq ((D.setting W).d (fun q => (D.setting W).d f q j) (s,x)))
      (fun _ _ => arraySq_nonneg _) (Finset.mem_univ i))
  have h₂ (i : Fin 3) : D.norm W 2 (timeLen (D.setting W) fun q => (D.setting W).d f q i) s ≤
      D.norm W 2 (gradLen (D.setting W) ((D.setting W).T f)) s +
        ENNReal.ofReal (3 * K * b) * (D.D₂ W f s + D.Z₀ W f s) := by
    refine (slice_add one_le_two (gradLen_continuous _ (smooth_T _ hf.smooth))
      (bracketLen_continuous _ hf.smooth) (fun z => abs_nonneg _) (fun z => ?_) s).trans
        (add_le_add_right ((Data.bracket hS hc hK hf).2.1 s) _)
    have h : (D.setting W).T (fun q => (D.setting W).d f q i) z =
        (D.setting W).d ((D.setting W).T f) z i + bracketArray (D.setting W) f z i :=
      (add_sub_cancel _ _).symm
    refine (congrArg abs h).trans_le ?_
    exact (abs_add_le _ _).trans (add_le_add (abs_le_length _ i)
      (abs_le_length (bracketArray (D.setting W) f z) i))
  refine (Finset.sum_le_sum fun i _ => add_le_add (h₁ i) (h₂ i)).trans ?_
  have hD : D.D₂ W f s = D.norm W 2 (hessLen (D.setting W) f) s +
      D.norm W 2 (gradLen (D.setting W) ((D.setting W).T f)) s := by
    rw [Framed.D₂,Framed.hessNorm,Framed.gradTimeNorm,herm_hessLen_real,herm_gradT_real]
  have h₉ : ENNReal.ofReal (9 * K * b) = 3 * ENNReal.ofReal (3 * K * b) := by
    rw [← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,h₉]
  set x := ENNReal.ofReal (3 * K * b) * (D.D₂ W f s + D.Z₀ W f s) with hx
  rw [mul_assoc 3,← hx,hD]
  push_cast
  calc _ ≤ 3 * (2 * D.norm W 2 (hessLen (D.setting W) f) s +
        (D.norm W 2 (gradLen (D.setting W) ((D.setting W).T f)) s + x)) +
          3 * D.norm W 2 (gradLen (D.setting W) ((D.setting W).T f)) s := le_self_add
    _ = _ := by ring

theorem mixed_abs (P p : ℝ≥0∞) (u : W.J × Space → ℝ) :
    D.mixed W P p (fun q => |u q|) = D.mixed W P p u :=
  congrArg (timeNorm W P) (funext fun t => eLpNorm_norm fun x => u (t,x))

/-- The source `□(e_i φ) = e_i F + R_i - 2 a_i T²φ` at a point. -/
theorem box_split {D : Framed S} (f : W.J × Space → ℝ) (i : Fin 3) (q : W.J × Space) :
    |(D.setting W).box (fun q => (D.setting W).d f q i) q| ≤
      gradLen (D.setting W) ((D.setting W).box f) q +
        (|signedComm (D.setting W) f i q| + 2 * lapseSecond (D.setting W) f q) := by
  have h : (D.setting W).box (fun q => (D.setting W).d f q i) q =
      (D.setting W).d ((D.setting W).box f) q i + (signedComm (D.setting W) f i q -
        2 * (D.setting W).a i q * (D.setting W).T ((D.setting W).T f) q) := by
    unfold signedComm boxComm Connection.operatorComm
    ring
  have h' : |2 * (D.setting W).a i q * (D.setting W).T ((D.setting W).T f) q| ≤
      2 * lapseSecond (D.setting W) f q := by
    rw [abs_mul,abs_mul,abs_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (abs_le_length (fun i => (D.setting W).a i q) i) (abs_nonneg _)) zero_le_two
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (abs_le_length _ i)
    ((abs_sub _ _).trans (add_le_add_right h' _)))

/-- The source of one frame derivative. -/
theorem box_component {D : Framed S} (hn : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1) (hf : SmoothScalar A f)
    (i : Fin 3) : D.mixed W 1 2 ((D.setting W).box fun q => (D.setting W).d f q i) ≤
      D.BF W f + (ENNReal.ofReal √2 * D.total W 2 (signedComm (D.setting W) f i) +
        2 * D.mixed W 1 2 (lapseSecond (D.setting W) f)) := by
  have cF := gradLen_continuous (D.setting W) (Atoms.smooth_box (D.setting W) hf)
  have cL := lapseSecond_continuous (D.setting W) hf
  have cs := signedComm_continuous (D.setting W) hf i
  have h₁ := mixed_add (D := D) (W := W) le_rfl one_le_two cF (cs.abs.add (cL.const_mul 2))
    (box_split f i)
  have h₂ : D.mixed W 1 2 (fun q => |signedComm (D.setting W) f i q| +
      2 * lapseSecond (D.setting W) f q) ≤
        D.mixed W 1 2 (fun q => |signedComm (D.setting W) f i q|) +
          D.mixed W 1 2 (fun q => 2 * lapseSecond (D.setting W) f q) :=
    mixed_add le_rfl one_le_two cs.abs (cL.const_mul 2) fun q =>
      (abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two
        (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))))).le
  have h₃ := D.measure_bounds W cs.measurable.enorm hn
  rw [mixed_abs,mixed_const_mul one_ne_zero ENNReal.one_ne_top one_le_two zero_le_two cL,
    ENNReal.ofReal_ofNat] at h₂
  rw [BF,herm_gradBox_real]
  exact h₁.trans (add_le_add_right (h₂.trans (add_le_add_left (h₃.2.2.1.trans h₃.2.1) _)) _)

/-- Cauchy–Schwarz in time on the actual interval, with the comparison of the measures. -/
theorem mixed_one (hn : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1) {G : W.J × Space → ℝ}
    (hG : Continuous G) : D.mixed W 1 2 G ≤
      ENNReal.ofReal √(2 * (W.b - W.a)) * D.total W 2 G := by
  have h₁ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := W.dt) (p := 1) (q := 2) one_le_two
    (D.slice_sup W hG one_le_two).1.aestronglyMeasurable
  have hl : 0 ≤ W.b - W.a := (sub_pos.mpr W.lt).le
  have h₂ : W.dt univ ^ (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal) =
      ENNReal.ofReal √(W.b - W.a) := by
    rw [W.dt_univ,Real.sqrt_eq_rpow,← ENNReal.ofReal_rpow_of_nonneg hl (by norm_num)]
    norm_num
  rw [h₂] at h₁
  refine h₁.trans ((mul_le_mul_left (D.measure_bounds W hG.measurable.enorm hn).2.1 _).trans_eq ?_)
  rw [Real.sqrt_mul zero_le_two,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  ring

/-- The sources of the frame derivatives. -/
theorem box_data {D : Data S} {β η : ℝ} (hD : D.Sections W K) (hS : D.Sobolev W K)
    (hc : D.Coefficients W b) (hm : D.Multiplier W β) (hK : 1 ≤ K)
    (hn : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1) (hη : max b β ≤ η) (h₀ : η ≤ η₀ K) (hf : Test A f) :
    ∑ i : Fin 3, D.mixed W 1 2 ((D.setting W).box fun q => (D.setting W).d f q i) ≤
      3 * D.BF W f + ENNReal.ofReal (√2 * (200 * K ^ 2 * η)) * (D.Y W f + D.Z W f) +
        6 * (ENNReal.ofReal (4 * b) * D.Y W f + ENNReal.ofReal (b * K) * D.BF W f) := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hη₀ : 0 ≤ η := hc.nonneg.trans ((le_max_left _ _).trans hη)
  have hs := threshold_small hK hη₀ h₀
  have hb : K * b ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hη) hK₀).trans (hs.1.trans (by norm_num))
  refine (Finset.sum_le_sum fun i _ => box_component hn hf.smooth i).trans ?_
  have h₂ := (Data.commutator hD hS hc hm hK hn hη h₀ hf).1
  have h₃ := (weighted_splitting hS hc hK hn hb hf).1
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_assoc (ENNReal.ofReal √2),add_assoc]
  refine add_le_add (le_of_eq (by norm_num)) (add_le_add (mul_le_mul_right h₂ _) ?_)
  rw [← mul_assoc]
  refine (mul_le_mul_right h₃ _).trans_eq (congrArg (· * _) ?_)
  norm_num

end Framed

section Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Connection.Setting I g t) {f : M → ℝ} (p : M)

/-- The gradient of the normal derivative by the normal derivatives of the array. -/
theorem gradT_length : gradLen C (C.T f) p ≤ mixedLen C f p + bracketLen C f p := by
  have h (i : Fin 3) : C.d (C.T f) p i =
      C.T (fun q => C.d f q i) p + -bracketArray C f p i := by
    unfold bracketArray
    ring
  have h₁ : gradLen C (C.T f) p = √(∑ i, C.d (C.T f) p i ^ 2) := rfl
  have h₂ : √(∑ i, (-bracketArray C f p i) ^ 2) = bracketLen C f p := by
    simp only [neg_sq]
    rfl
  rw [h₁]
  simp only [h]
  exact (length_add_le _ _).trans_eq (congrArg (mixedLen C f p + ·) h₂)

end Pointwise

namespace Data

variable {S : ℝ} {D : Data S} {W : Window S} {b β η K : ℝ} {f : W.J × Space → ℝ}

/-- The left side of the first energy bound. -/
def firstSide (D : Data S) (W : Window S) (f : W.J × Space → ℝ) : ℝ≥0∞ :=
  (⨆ t, D.norm W 2 (gradLen (D.setting W) f) t + D.norm W 2 (timeLen (D.setting W) f) t) +
    ⨆ H : Face D W, H.norm 2 (H.screen f) + H.norm 2 (H.ray f)

/-- The norm Y is bounded by the first energies of the frame derivatives and the bracket. -/
theorem Y_le_sum (hS : D.Sobolev W K) (hc : D.Coefficients W b) (hK : 1 ≤ K) (hf : Test A f) :
    D.Y W f ≤ ∑ i : Fin 3, D.firstSide W (fun q => (D.setting W).d f q i) +
      ENNReal.ofReal (3 * K * b) * (D.Y W f + D.Z W f) := by
  have hr (t : W.J) : Continuous fun x : Space => (t,x) := continuous_const.prodMk continuous_id
  have hd (i : Fin 3) := smooth_d (D.setting W) hf.smooth i
  have hB := (bracket hS hc hK hf).2.2.1
  have h₁ (t : W.J) : D.secondNorm W f t + D.gradTimeNorm W f t ≤
      ∑ i : Fin 3, (D.norm W 2 (gradLen (D.setting W) fun q => (D.setting W).d f q i) t +
        D.norm W 2 (timeLen (D.setting W) fun q => (D.setting W).d f q i) t) +
          ENNReal.ofReal (3 * K * b) * (D.Y W f + D.Z W f) := by
    rw [Framed.secondNorm,Framed.gradTimeNorm,herm_secondLen_real,herm_gradT_real,
      Finset.sum_add_distrib,add_assoc]
    refine add_le_add ?_ ?_
    · refine (eLpNorm_mono_real fun x => ?_).trans (array_sum (fun i =>
        ((gradLen_continuous (D.setting W) (hd i)).comp (hr t)).aestronglyMeasurable) one_le_two)
      rw [Real.norm_of_nonneg (show 0 ≤ secondLen (D.setting W) f (t,x) from Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => (le_of_eq ?_))
      exact (Real.sq_sqrt (arraySq_nonneg _)).symm
    · refine (Framed.slice_add one_le_two (mixedLen_continuous (D.setting W) hf.smooth)
        (bracketLen_continuous (D.setting W) hf.smooth) (fun z => gradLen_nonneg _ _ z)
        (fun z => gradT_length (D.setting W) z) t).trans (add_le_add ?_ ((le_iSup (fun t =>
          D.norm W 2 (bracketLen (D.setting W) f) t) t).trans hB))
      refine (array_sum (fun i => ((scalar_continuous (smooth_T (D.setting W) (hd i))).comp
        (hr t)).aestronglyMeasurable) one_le_two).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Framed.normal_norm 2 t).ge
  have h₂ (H : Face D W) : H.derivNorm f ≤ ∑ i : Fin 3,
      (H.norm 2 (H.screen fun q => (D.setting W).d f q i) +
        H.norm 2 (H.ray fun q => (D.setting W).d f q i)) := by
    rw [Face.derivNorm,H.herm_screen_real,H.herm_ray_real,Finset.sum_add_distrib]
    exact add_le_add (array_sum (fun i => (H.screen_continuous (hd i)).aestronglyMeasurable)
      one_le_two) (array_sum (fun i => (H.ray_continuous (hd i)).aestronglyMeasurable) one_le_two)
  have h₃ : D.Y W f = (⨆ t, D.secondNorm W f t + D.gradTimeNorm W f t) +
      ⨆ H : Face D W, H.derivNorm f := rfl
  have h₄ : (⨆ t, D.secondNorm W f t + D.gradTimeNorm W f t) ≤ ∑ i : Fin 3, (⨆ t,
      D.norm W 2 (gradLen (D.setting W) fun q => (D.setting W).d f q i) t +
        D.norm W 2 (timeLen (D.setting W) fun q => (D.setting W).d f q i) t) +
          ENNReal.ofReal (3 * K * b) * (D.Y W f + D.Z W f) :=
    iSup_le fun t => (h₁ t).trans (add_le_add_left (Finset.sum_le_sum fun i _ =>
      le_iSup (fun t => D.norm W 2 (gradLen (D.setting W) fun q => (D.setting W).d f q i) t +
        D.norm W 2 (timeLen (D.setting W) fun q => (D.setting W).d f q i) t) t) _)
  have h₅ : (⨆ H : Face D W, H.derivNorm f) ≤ ∑ i : Fin 3, ⨆ H : Face D W,
      H.norm 2 (H.screen fun q => (D.setting W).d f q i) +
        H.norm 2 (H.ray fun q => (D.setting W).d f q i) :=
    iSup_le fun H => (h₂ H).trans (Finset.sum_le_sum fun i _ =>
      le_iSup (fun H : Face D W => H.norm 2 (H.screen fun q => (D.setting W).d f q i) +
        H.norm 2 (H.ray fun q => (D.setting W).d f q i)) H)
  have h₆ := add_le_add h₄ h₅
  rw [← h₃] at h₆
  refine h₆.trans_eq ?_
  simp only [firstSide]
  rw [Finset.sum_add_distrib,add_right_comm]

/-- The forcing norms, `B_F ≤ √(2|I|) J_F` for a real test. -/
theorem forcing_compare (hn : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1) (hf : SmoothScalar A f) :
    D.BF W f ≤ ENNReal.ofReal √(2 * (W.b - W.a)) * D.JF W f := by
  rw [Framed.BF,Framed.JF,herm_gradBox_real]
  exact Framed.mixed_one hn (gradLen_continuous (D.setting W) (Atoms.smooth_box (D.setting W) hf))

/-- **Lemma** `st:fd156-1:preliminary`. -/
theorem preliminary (hB : D.Balance W) (hD : D.Sections W K) (hS : D.Sobolev W K)
    (hc : D.Coefficients W b) (hm : D.Multiplier W β) (hK : 1 ≤ K)
    (hn : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1) (hη : max b β ≤ η) (h₀ : η ≤ η₀ K) (hf : Test A f)
    (s : W.J) : D.Y W f ≤ ENNReal.ofReal (C₁ K) * (D.D₂ W f s + D.BF W f +
        ENNReal.ofReal η * (D.Y W f + D.Z W f + D.Z₀ W f s)) ∧
      D.Y W f ≤ ENNReal.ofReal (6 * C₁ K) *
        (D.D₂ W f s + D.BF W f + ENNReal.ofReal η * D.Z₀ W f s) ∧
      D.Z W f ≤ ENNReal.ofReal (20 * C₁ K) * (D.Z₀ W f s + D.D₂ W f s + D.BF W f) := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hbη : b ≤ η := (le_max_left _ _).trans hη
  have hβη : β ≤ η := (le_max_right _ _).trans hη
  have hη₀ : 0 ≤ η := hc.nonneg.trans hbη
  obtain ⟨hs₁,hs₂⟩ := threshold_small hK hη₀ h₀
  have hKb : K * b ≤ K * η := mul_le_mul_of_nonneg_left hbη hK₀
  obtain ⟨-,-,-,-,-,fY,fZ,f₀,fJ⟩ := cap_balance D W hf hB
  have fB : D.BF W f ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fJ.ne) (forcing_compare hn hf.smooth)
  have ht (i : Fin 3) := (Atoms.test_derivative (D.setting W) hf i.succ).1
  have h₁ (i : Fin 3) := first_energy hB (fun q => (hn q).2) hc hm (by linarith) (ht i) s
  have h₂ := Framed.cap_data hS hc hK (by linarith) hf s
  have h₃ := Framed.box_data hD hS hc hm hK hn hη h₀ hf
  have h₄ : ∑ i : Fin 3, D.firstSide W (fun q => (D.setting W).d f q i) ≤ 24 *
      ((6 * D.D₂ W f s + ENNReal.ofReal (9 * K * b) * (D.D₂ W f s + D.Z₀ W f s)) + (3 * D.BF W f +
        ENNReal.ofReal (√2 * (200 * K ^ 2 * η)) * (D.Y W f + D.Z W f) +
          6 * (ENNReal.ofReal (4 * b) * D.Y W f + ENNReal.ofReal (b * K) * D.BF W f))) := by
    refine (Finset.sum_le_sum fun i _ => h₁ i).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    rw [Finset.sum_add_distrib]
    exact add_le_add h₂ h₃
  have h₅ := preliminary_constant hK hc.nonneg hbη (hs₁.trans (by norm_num)) fY.ne fZ.ne
    (f₀ s).2.ne (f₀ s).1.ne fB ((Y_le_sum hS hc hK hf).trans (add_le_add_left h₄ _))
  exact ⟨h₅,preliminary_absorb hK hη₀ (threshold hK h₀) fY.ne fZ.ne (f₀ s).2.ne (f₀ s).1.ne fB h₅
    (transport hS hc hK (fun q => (hn q).2) (by linarith) hf s)⟩

end Data
end Curvature.ProductSlab
