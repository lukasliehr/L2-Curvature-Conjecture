import Curvature.LowReference.Forcing.Lapse
import Curvature.LowReference.Improvement.Curvature
import Curvature.LowReference.Improvement.Fixed
import Curvature.LowReference.Improvement.Quadratic

/-!
# One endpoint estimate and the intrinsic inputs

Lemma `st:fd180-2:uniform`. For fixed low choices and `K_R ≥ 1` there are thresholds `d_lim, δ` and
constants `C_fin, C_wave, C_L`, chosen before M, such that every prepared prefix with its record of
the two errors at `(K_R,η)` satisfies `Φ_j(S) ≤ (C_fin/M) b_j` for `j ∈ J_ref` and `D(S) ≤ C_finε`
if `d_* ≤ d_lim` and `ε ≤ δ/M⁴`. The same prefix has the fields (a), (b) of `st:fd179-1:low` at the
size `m = Mε` with a constant `C_g` chosen after M, fixed phase data for both signs at comparison
two and one completed short datum. The numbers `C_R`, J and the bound of `C_I'` are the explicit
constants `residualCost`, `testCost` and `capBound` of the low choices.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Aggregation.AssembledError (ErrorRecord)
open Initial.Annulus (Parameters)
open LowReference (ProductEstimates WaveEstimates)
open LowReference.CapCore (recordProduct)
open Optical.NormalData (Sign)
open ProductSlab (cauchyConstant)
open ProductSlab.FixedPhase (connectionConstant)
open Recovery.Budgets (ShortDatum)
open Strategy (ReferenceLabel)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The conclusions of `st:fd180-2:uniform` for one prefix, where `m = Mε`. -/
structure Prefix.UniformBounds {Q : PrefixChoices p} {M d ε : ℝ} (N : Prefix.{u} Q M d ε)
    (K_R C_L Cfin Cwave Cg : ℝ) : Prop where
  /-- `Φ_j(S) ≤ (C_fin/M) b_j` for `j ∈ J_ref` -/
  quantities : ∀ j ∈ ReferenceLabel.all, N.record.datum.R.Φ N.record.length.1 le_rfl j ≤
    ENNReal.ofReal (Cfin/M*ReferenceLabel.bound M ε j)
  /-- `D(S) ≤ C_fin ε` -/
  distortion : N.record.distortion N.record.S ≤ ENNReal.ofReal (Cfin*ε)
  /-- (a) of `st:fd179-1:low` at the size m -/
  product : ProductEstimates N.record.reference.framed Cg (M*ε)
  /-- (b) of `st:fd179-1:low` at the size m -/
  estimates : WaveEstimates N.record.reference.framed N.record.reference.entries Cg (M*ε)
  /-- the fixed signed phase data at comparison two -/
  fixed : ∀ σ : Sign, N.record.phases.Fixed σ 2
  /-- `N_n ≤ C_L m` -/
  slope : N.optical.wave.chart.cut.whole.slope ≤ ENNReal.ofReal (C_L*(M*ε))
  /-- One short datum of `st:fm161-2:short-data` at `Λ = 2`, `K = C_S = K_W`, the weight of the
  record and `C_Lm`. The first test and the bound of the wave constant by `C_wave` are fields of
  `ShortDatum`, and the second test is the field `small` of its short data. Both tests are at the
  same `C_U`, `C_I' ≤ C̄_I` and `α = C_Rm`. -/
  short : ∃ D : ShortDatum.{0} N.record.reference.wave Cwave, D.Λ = 2 ∧ D.K = Q.wave.K ∧
    D.ε = ε ∧ D.M = M ∧ D.θ = Q.wave.η ∧ D.N = C_L*(M*ε) ∧ D.C_S = Q.wave.K ∧
      D.data.impulse.C_U = cauchyConstant Q.wave.K ∧ D.data.impulse.C_I ≤ Q.capBound ∧
        D.data.alpha = Q.residualCost K_R*(M*ε)

/-- One row of the table at the end of the proof: a quantity at most `as` with `a ≤ C` and
`Ms ≤ b` is at most `(C/M)b`. -/
theorem table_row {x : ℝ≥0∞} {a C M s b : ℝ} (hM : 0 < M) (hs : 0 ≤ s) (hC : 0 ≤ C) (ha : a ≤ C)
    (hb : M*s ≤ b) (h : x ≤ ENNReal.ofReal (a*s)) : x ≤ ENNReal.ofReal (C/M*b) := by
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc a*s ≤ C*s := mul_le_mul_of_nonneg_right ha hs
    _ = C/M*(M*s) := by field_simp
    _ ≤ C/M*b := mul_le_mul_of_nonneg_left hb (div_nonneg hC hM.le)

/-- **Lemma** `st:fd180-2:uniform`. The thresholds and the constants `C_fin, C_wave, C_L` depend on
the low choices and on `K_R`, and `C_g` depends also on M. -/
theorem uniform_estimate (Q : PrefixChoices p) {K_R : ℝ} (hK : 1 ≤ K_R) :
    ∃ dlim δ Cfin Cwave C_L : ℝ, 0 < dlim ∧ 0 < δ ∧ 1 ≤ Cfin ∧ 1 ≤ Cwave ∧ 1 ≤ C_L ∧
      δ ≤ min (1/C_L) (1/(2*Q.residualCost K_R*Q.testCost)) ∧
      ∀ {M : ℝ}, 1 ≤ M → ∃ Cg : ℝ, 1 ≤ Cg ∧ ∀ {d ε : ℝ} (N : Prefix.{u} Q M d ε),
        d ≤ dlim → ε ≤ δ/M^4 → ErrorRecord (recordProduct N.record) K_R N.record.q.η →
          N.UniformBounds K_R C_L Cfin Cwave Cg := by
  obtain ⟨C_L,hL₁,hL⟩ := leaf_bounds.{u} Q.low
  obtain ⟨d₂,δ₂,Cz,hd₂,hδ₂,-,hz,hrem⟩ := remainder_bounds.{u} Q
  obtain ⟨d₃,δ₃,CF,hd₃,hδ₃,hF,hforce⟩ := forcing.{u} Q
  have hW : 1 ≤ Q.waveBound := Q.one_le_waveBound
  have hY : 1 ≤ 10^6*Q.wave.K^2*Cz :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ Q.wave.one_le)) hz
  obtain ⟨Cs,hs,hscr⟩ := screen_bounds.{u} Q hY hz
  obtain ⟨d₄,δ₄,hd₄,hδ₄,hcurv⟩ := curvature_step.{u} Q
  have hP : 1 ≤ 18*Q.waveBound*(Cz+1)+Cz := by
    have : 0 ≤ 18*Q.waveBound*(Cz+1) := by positivity
    linarith
  set CP : ℝ := 18*Q.waveBound*(Cz+1)+Cz with hCP
  obtain ⟨Cc,hc,hcurv⟩ := hcurv hP hs
  have hq : 0 ≤ bilinearCost CP Cs Cz := by
    have h₁ := one_le_bilinearConstant
    rw [bilinearCost]
    positivity
  set Cq : ℝ := bilinearCost CP Cs Cz
  have hx : 0 ≤ connectionConstant (Q.fixedCost C_L Cz) :=
    connectionConstant_nonneg (Q.fixedCost_nonneg (zero_le_one.trans hL₁) (zero_le_one.trans hz))
  set Cx : ℝ := connectionConstant (Q.fixedCost C_L Cz)
  have hb : 1 ≤ 1+Cq+Cx := by linarith
  set Cb : ℝ := 1+Cq+Cx with hCb
  have hFb : 1 ≤ CF*Cb := one_le_mul_of_one_le_of_one_le hF hb
  have hA : 1 ≤ CF*Cb+Cx+Cc := by linarith
  have hR₁ : 1 ≤ Q.residualCost K_R := Q.one_le_residualCost hK
  have hJ : 1 ≤ Q.testCost := Q.one_le_testCost
  have hL₀ : 0 < C_L := zero_lt_one.trans_le hL₁
  have hRJ : 0 < 2*Q.residualCost K_R*Q.testCost := by positivity
  refine ⟨min d₂ (min d₃ d₄),min 1 (min δ₂ (min δ₃ (min δ₄ (min (1/C_L)
      (1/(2*Q.residualCost K_R*Q.testCost)))))),18*(CF*Cb)+Cq+Cx+Cc,Q.waveBound,C_L,
    lt_min hd₂ (lt_min hd₃ hd₄),lt_min zero_lt_one (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₄
      (lt_min (one_div_pos.mpr hL₀) (one_div_pos.mpr hRJ))))),by linarith,hW,hL₁,
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))),fun {M} hM => ?_⟩
  set δ : ℝ := min 1 (min δ₂ (min δ₃ (min δ₄ (min (1/C_L)
    (1/(2*Q.residualCost K_R*Q.testCost)))))) with hδ
  have k₁ : δ ≤ 1 := min_le_left _ _
  have k₂ : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have k₃ : δ ≤ δ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k₄ : δ ≤ δ₄ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have k₅ : δ ≤ min (1/C_L) (1/(2*Q.residualCost K_R*Q.testCost)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  obtain ⟨Cg,hg₁,hg⟩ := intrinsic_fields.{u} Q hz hA hM
  refine ⟨Cg,hg₁,fun {d ε} N hd hε E => ?_⟩
  have H : SmallSizes δ M ε := small_sizes k₁ hM N.record.scale.1 hε
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hε₀ : 0 < ε := H.pos
  have hm₀ : 0 < M*ε := mul_pos hM₀ hε₀
  have hz₀ : 0 ≤ Cz := zero_le_one.trans hz
  have hm₂ : (M*ε)^2 ≤ M*(M*ε)^2 := le_mul_of_one_le_left (sq_nonneg _) hM
  -- the three numerical tests of the representation
  have t₁ : C_L*(M*ε) ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hL₀).mp (H.size.trans (k₅.trans (min_le_left _ _)))
  have t₃ : Q.residualCost K_R*(M*ε)*Q.testCost ≤ 1/2 := by
    have := (le_div_iff₀ hRJ).mp (H.size.trans (k₅.trans (min_le_right _ _)))
    linarith
  have t₂ : K_R*N.record.q.η ≤ 1 := by
    have h₁ : K_R*N.record.q.η ≤ Q.residualCost K_R*(M*ε) := by
      change K_R*(Q.C₀*(M*ε)) ≤ Q.C₀*√2*K_R*(M*ε)
      have h₂ : 0 ≤ Q.C₀*K_R*(M*ε) := mul_nonneg (mul_nonneg
        (zero_le_one.trans Q.one_le_C₀) (zero_le_one.trans hK)) hm₀.le
      have h₃ := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr one_le_two) h₂
      linarith
    have h₂ : Q.residualCost K_R*(M*ε) ≤ Q.residualCost K_R*(M*ε)*Q.testCost :=
      le_mul_of_one_le_right (by positivity) hJ
    linarith
  -- step 1
  have a₁ := hL N.record
  have a₂ := hrem N (hd.trans (min_le_left _ _)) (H.size.trans k₂)
  have a₃ := hforce N (hd.trans ((min_le_right _ _).trans (min_le_left _ _))) (H.size.trans k₃)
  obtain ⟨R⟩ := N.exists_representation E hL₁ a₁ a₂ a₃ t₁ t₂ t₃
  have hB : ENNReal.ofReal (∑ a, (R.radial a).budget) + N.record.remainderNorm ≤
      ENNReal.ofReal (CP*ε) := by
    refine add_scaled (by positivity) hz₀ hε₀.le
      ((ENNReal.ofReal_le_ofReal ((R.budget_sum hz₀).trans ?_)))
      ((a₂.error_time hz₀).2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hm₂.trans H.quadratic) hz₀)))
    rw [mul_assoc (18*Q.waveBound)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [H.quadratic]
  -- step 2
  have a₄ := hscr N a₂ (R.classical_le hz)
  have a₅ := hcurv N R.radial H (hd.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (H.size.trans k₄) hB a₄
  obtain ⟨q₅,q₇,q₈⟩ := bilinear_step N R.radial H k₁ hP hs hz hB a₄ a₂
  obtain ⟨q₉,q₁₁⟩ := R.fixed_step H k₁ hL₁ hz a₁ a₂
  -- step 3
  have hbq : (M*ε)^2 ≤ Cb*(M*ε)^2 := le_mul_of_one_le_left (sq_nonneg _) hb
  have up {x : ℝ≥0∞} {a s b : ℝ} (hs : 0 ≤ s) (ha : a ≤ b) (h : x ≤ ENNReal.ofReal (a*s)) :
      x ≤ ENNReal.ofReal (b*s) :=
    h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha hs))
  have hQ : N.record.QuadraticBounds (Cb*(M*ε)^2) := by
    have e₁ : Cq ≤ Cb := by linarith
    have e₂ : Cx ≤ Cb := by linarith
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact up (sq_nonneg _) e₁ (le_self_add.trans q₅)
    · exact up (sq_nonneg _) e₁ (le_add_self.trans q₅)
    · exact up (sq_nonneg _) e₁ q₇
    · exact up (sq_nonneg _) e₂ (le_self_add.trans q₉)
    · exact up (sq_nonneg _) e₂ (le_add_self.trans q₉)
  have hS : N.record.datum.R.Φ N.record.length.1 le_rfl none ≤
      ENNReal.ofReal (18*(CF*Cb)*(M*ε)^2) :=
    (a₃.total _ hbq hQ).trans_eq (congrArg _ (by ring))
  have hI : N.record.LapseInput (CF*Cb+Cx+Cc) := by
    refine ⟨a₃.source_input hbq hQ ?_,up hm₀.le (by linarith) (le_add_self.trans q₁₁),?_,
      fun z hz => (a₅.electric z hz).trans
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
    · change CF*(Cb*(M*ε)^2) ≤ (CF*Cb+Cx+Cc)*(M*ε)^2
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    · refine a₅.temporal.trans (ENNReal.ofReal_le_ofReal ?_)
      change Cc*(M*(M*ε)^2) ≤ (CF*Cb+Cx+Cc)*M*(M*ε)^2
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM₀.le (sq_nonneg _))
  obtain ⟨f₁,f₂⟩ := hg N a₂ hI
  -- the table of the ratios
  have hC : 0 ≤ 18*(CF*Cb)+Cq+Cx+Cc := by linarith
  have r₁ : M*ε ≤ ReferenceLabel.bound M ε (some .b1) := le_rfl
  have r₂ : M*(M*ε)^2 ≤ M^3*ε^2 := le_of_eq (by ring)
  have r₃ : M*ε ≤ M^2*ε := by
    refine mul_le_mul_of_nonneg_right ?_ hε₀.le
    exact le_self_pow₀ hM two_ne_zero
  have r₄ : M*(M*ε) ≤ M^2*ε := le_of_eq (by ring)
  have r₅ : M*(ε*(M*ε)^2) ≤ M^4*ε^3 := by
    have h : M^3*ε^3 ≤ M^4*ε^3 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) (by positivity)
    exact (le_of_eq (by ring)).trans h
  have hU : 3*10^6*Q.wave.K^2 = cauchyConstant Q.wave.K := by
    rw [cauchyConstant,ProductSlab.chartConstant,ProductSlab.C₁]
    ring
  refine ⟨fun j hj => ?_,up hε₀.le (by linarith) a₅.distortion,f₁,f₂,N.optical.fixed,
    N.optical.slope_le a₁,R.short,rfl,rfl,rfl,rfl,rfl,rfl,rfl,R.constant_U.trans hU,
    R.constant_I,R.residual⟩
  rcases j with _ | j
  · exact table_row hM₀ (sq_nonneg _) hC (by linarith) r₂ hS
  · cases j with
    | b1 => exact table_row hM₀ hε₀.le hC (by linarith) le_rfl (le_self_add.trans a₅.curvature)
    | b2 => exact table_row hM₀ hε₀.le hC (by linarith) le_rfl (le_add_self.trans a₅.curvature)
    | b3 => exact table_row hM₀ hε₀.le hC (by linarith) le_rfl a₅.spatial
    | b4 => exact table_row hM₀ hε₀.le hC (by linarith) le_rfl (a₅.temporal.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left H.quadratic (by linarith))))
    | b5 => exact table_row hM₀ (sq_nonneg _) hC (by linarith) r₂ (le_self_add.trans q₅)
    | b6 => exact table_row hM₀ (sq_nonneg _) hC (by linarith) r₂ (le_add_self.trans q₅)
    | b7 => exact table_row hM₀ (sq_nonneg _) hC (by linarith) r₂ q₇
    | b8 => exact absurd hj (by decide)
    | b8' => exact table_row hM₀ hε₀.le hC (by linarith) r₃ q₈
    | b9 => exact table_row hM₀ (sq_nonneg _) hC (by linarith) r₂ (le_self_add.trans q₉)
    | b10 => exact table_row hM₀ (sq_nonneg _) hC (by linarith) r₂ (le_add_self.trans q₉)
    | b11 => exact table_row hM₀ hm₀.le hC (by linarith) r₄ (le_self_add.trans q₁₁)
    | b12 => exact table_row hM₀ hm₀.le hC (by linarith) r₄ (le_add_self.trans q₁₁)
    | b13 => exact absurd hj (by decide)
    | b13' => exact table_row hM₀ (by positivity) hC (by linarith) r₅ a₅.work

end Curvature.NormalRecord
