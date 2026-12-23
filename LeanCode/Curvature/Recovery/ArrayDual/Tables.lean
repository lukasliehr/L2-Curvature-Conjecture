import Curvature.ProductSlab.Sources.FamilyBounds
import Curvature.Recovery.ArrayDual.Sizes
import Curvature.Recovery.CurlClasses

/-!
# Bounds for the two curl tables

Lemma `st:fd171-2:tables`. The low bounds and the sizes of the connection and of the lapse bound
every factor of the tables of `st:massless-baseline:curl-classes` by `(2L + C_S) m` in the norm of
its slot. The reciprocal space exponents of each row have sum `1/2` and `5/6`, and at most one time
exponent is two. Hence each product has the size `m²`, and a member of a table with constant `K` is
a sum of at most `K` products with coefficients of modulus at most `K`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (Family sign)
open Framed (len len_nonneg)
open GlobalChart (sobolevFactor)
open NormalizedPhase.Interval
open Recovery (CurlClasses.Table)
open ReferenceLapse (one_le_sobolev)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {Λ L S m s c K : ℝ} {z : ChartPoint}

/-! ### Entries of the families -/

private theorem abs_sign_mul (α : Fin 4) (x : ℝ) : |sign α * x| = |x| := by
  have h : |sign α| = 1 := by
    rcases (mul_self_eq_one_iff (a := sign α)).mp (Connection.sign_mul α) with h | h <;> rw [h]
    · exact abs_one
    · rw [abs_neg,abs_one]
  rw [abs_mul,h,one_mul]

/-- The second frame derivatives of the entries of `A₀` are at most the length of `d(dA₀)`. -/
theorem Framed.second_time_bound (B : Framed s) (hz : z ∈ slab s)
    (h : (Family.d (.d .time)).Index) :
    |B.value (.d (.d .time)) h z| ≤ len (B.d (B.d B.pairs₀)) z := by
  obtain ⟨l,m,α,β⟩ := h
  change |fderivWithin ℝ (fun y => fderivWithin ℝ (fun y => B.A 0 y α β) (slab s) y (B.e m.succ y))
    (slab s) z (B.e l.succ z)| ≤ _
  have H := B.skew_temporal.along B (B.e_smooth m.succ)
  rw [B.deriv_scale (c := sign α) (fun y hy => B.deriv_scale
    (fun y _ => B.entry_sign 0 α β y) (B.conn_smooth 0 α β) hy (B.e m.succ y))
      (H.smooth α β) hz,abs_sign_mul]
  refine ((H.along B (B.e_smooth l.succ)).entry_le hz α β).trans
    ((len_direction_le B.toFields (fun p => B.d B.pairs₀ (m,p)) l z).trans ?_)
  exact arrayNorm_injective (φ := fun p : Fin 3 × Strategy.Pair => (p.1,(m,p.2)))
    (fun p q h => Prod.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2)
      fun a => B.d (B.d B.pairs₀) a z

/-! ### Factors -/

/-- The norms of the factors of the two curl tables. -/
structure Framed.CurlFactors (P : Framed s) (c : ℝ) : Prop where
  curv : FamilyBound P.toFields .curv ⊤ 2 c
  space_T : FamilyBound P.toFields (.T .space) ⊤ 2 c
  space_d : FamilyBound P.toFields (.d .space) ⊤ 2 c
  time_d : FamilyBound P.toFields (.d .time) ⊤ 2 c
  time_d_three : FamilyBound P.toFields (.d .time) ⊤ 3 c
  accel_T : FamilyBound P.toFields (.T .accel) ⊤ 3 c
  accel_d : FamilyBound P.toFields (.d .accel) ⊤ 3 c
  time_dd : FamilyBound P.toFields (.d (.d .time)) ⊤ (3/2) c
  time_top : FamilyBound P.toFields .time 2 ⊤ c
  time_T : FamilyBound P.toFields (.T .time) 2 (42/13) c
  time_Td : FamilyBound P.toFields (.d (.T .time)) 2 (14/9) c
  space : ∀ p ∈ Icc (2:ℝ≥0∞) 6, FamilyBound P.toFields .space ⊤ p c
  time : ∀ p ∈ Icc (4:ℝ≥0∞) 6, FamilyBound P.toFields .time ⊤ p c
  accel : ∀ p : ℝ≥0∞, 2 ≤ p → FamilyBound P.toFields .accel ⊤ p c

/-- The low forcing data bound all factors. -/
theorem LowForcingData.curl_factors (D : LowForcingData Λ L S m) :
    D.toFramed.CurlFactors ((2*L + sobolevFactor Λ) * m) := by
  have hm := D.size.le
  have h₁ : 1 ≤ sobolevFactor Λ := one_le_sobolev D.one_le_Λ
  have h₂ := D.one_le_L
  have hc : 0 ≤ (2*L + sobolevFactor Λ) * m := mul_nonneg (by linarith) hm
  have a₁ : ENNReal.ofReal m ≤ ENNReal.ofReal ((2*L + sobolevFactor Λ) * m) :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hm (by linarith))
  have a₂ : ENNReal.ofReal (sobolevFactor Λ * m) ≤
      ENNReal.ofReal ((2*L + sobolevFactor Λ) * m) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hm)
  have a₃ : ENNReal.ofReal (2*L*m) ≤ ENNReal.ofReal ((2*L + sobolevFactor Λ) * m) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hm)
  have a₄ : ENNReal.ofReal (L*m) ≤ ENNReal.ofReal ((2*L + sobolevFactor Λ) * m) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hm)
  have of {ι : Type} [Fintype ι] {U : ι → ChartPoint → ℝ} {F : Family} {h z : ℝ≥0∞} {x : ℝ≥0∞}
      (hU : D.mixed h z U ≤ x) (hx : x ≤ ENNReal.ofReal ((2*L + sobolevFactor Λ) * m))
      (hle : ∀ y ∈ slab S, ∀ i : F.Index, |D.value F i y| ≤ len U y) :
      FamilyBound D.toFields F h z ((2*L + sobolevFactor Λ) * m) := fun i =>
    .of_len (D.value_smooth F i).continuousOn hc (hU.trans hx) fun y hy => hle y hy i
  have T := D.temporal_bounds
  have A := D.lapse_bounds
  exact {
    curv := of D.curvature a₁ fun y hy i => by
      refine le_trans (le_of_eq ?_) (Fields.entry_le_len D.R i y)
      change |D.F i y| = _
      rw [D.F_eq hy,abs_sign_mul]
    space_T := of D.rate a₁ fun y hy => (D.value_bounds hy).2.2.1
    space_d := of (split_le D.spatial).2 a₁ fun y hy => (D.value_bounds hy).2.2.2.1
    time_d := of T.d_two a₁ fun y hy => (D.value_bounds hy).2.2.2.2.2.1
    time_d_three := of T.d_three a₁ fun y hy => (D.value_bounds hy).2.2.2.2.2.1
    accel_T := of A.rate_three a₄ fun y _ i => Fields.entry_le_len D.rateArray i y
    accel_d := of D.d_acceleration_bound a₁ fun y _ i => Fields.entry_le_len (D.d D.a) i y
    time_dd := of T.dd a₁ fun y hy => D.second_time_bound hy
    time_top := of T.sup a₁ fun y hy => (D.value_bounds hy).2.1
    time_T := of T.rate a₁ fun y hy => (D.value_bounds hy).2.2.2.2.1
    time_Td := of T.d_rate a₁ fun y hy => (D.value_bounds hy).2.2.2.2.2.2
    space := fun _ hp => of (D.pairs_bound hp) a₂ fun y hy => (D.value_bounds hy).1
    time := fun _ hp => of (D.temporal_bound hp) a₂ fun y hy => (D.value_bounds hy).2.1
    accel := fun _ hp => of (D.acceleration_bound hp) a₃ fun y _ i =>
      Fields.entry_le_len D.a i y }

/-! ### Rows -/

private theorem inverse_add {a b c : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a.toReal⁻¹ + b.toReal⁻¹ = c.toReal⁻¹) : a⁻¹ + b⁻¹ = c⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr ha,
    ENNReal.inv_ne_top.mpr hb⟩) (ENNReal.inv_ne_top.mpr hc),ENNReal.toReal_add
      (ENNReal.inv_ne_top.mpr ha) (ENNReal.inv_ne_top.mpr hb),ENNReal.toReal_inv,
    ENNReal.toReal_inv,ENNReal.toReal_inv]
  exact h

namespace Framed.CurlFactors

variable {P : Framed s} {F : ℝ} (H : P.CurlFactors (F*m)) (hs : s ≤ 1) (hF : 1 ≤ F) (hm₁ : m ≤ 1)

private theorem top_ne : (⊤:ℝ≥0∞) ≠ 0 := ENNReal.top_ne_zero
private theorem top_two : (⊤:ℝ≥0∞)⁻¹ + 2⁻¹ = 2⁻¹ := by simp
private theorem two_top : (2:ℝ≥0∞)⁻¹ + ⊤⁻¹ = 2⁻¹ := by simp
private theorem top_top : (⊤:ℝ≥0∞)⁻¹ + ⊤⁻¹ = ⊤⁻¹ := by simp

private theorem six_three : (6:ℝ≥0∞)⁻¹ + 3⁻¹ = 2⁻¹ :=
  inverse_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem six_six : (6:ℝ≥0∞)⁻¹ + 6⁻¹ = 3⁻¹ :=
  inverse_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem three_two : (3:ℝ≥0∞)⁻¹ + 2⁻¹ = (6/5)⁻¹ :=
  inverse_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem two_factors (hF : 1 ≤ F) : F*m*(F*m) ≤ F^3*m^2 := by
  have h : F*m*(F*m) = F^2*m^2 := by ring
  rw [h]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hF (by norm_num)) (sq_nonneg m)

private theorem three_factors (hF : 1 ≤ F) (hm₁ : m ≤ 1) :
    F*m*(F*m)*(F*m) ≤ F^3*m^2 := by
  have h₀ : 0 ≤ F := zero_le_one.trans hF
  have h : F*m*(F*m)*(F*m) = F^3*m^2*m := by ring
  rw [h]
  exact mul_le_of_le_one_right (by positivity) hm₁

include H

/-- The entries of `A` and `a` in the common range of the exponents. -/
theorem space_accel {p : ℝ≥0∞} (hp : p ∈ Icc (2:ℝ≥0∞) 6) :
    FamilyBound P.toFields (.space + .accel) ⊤ p (F*m) :=
  (H.space p hp).union (H.accel p hp.1)

/-- The entries of `A` and `A₀` in the norm with the space exponent six. -/
theorem conn_six : FamilyBound P.toFields Family.conn ⊤ 6 (F*m) :=
  (H.space 6 ⟨by norm_num,le_rfl⟩).union (H.time 6 ⟨by norm_num,le_rfl⟩)

theorem conn_square : FamilyBound P.toFields (Family.conn * Family.conn) ⊤ 3 (F*m*(F*m)) :=
  H.conn_six.prod P.metricFamily H.conn_six six_six top_top top_ne top_ne

include hs hF hm₁

/-- The products of the divergence table. -/
theorem divergence_family :
    FamilyBound P.toFields Recovery.CurlClasses.divergence 2 2 (F^3*m^2) := by
  have hB := P.metricFamily
  have c₂ := two_factors (m := m) hF
  have e : (21/4:ℝ≥0∞)⁻¹ + (42/13)⁻¹ = 2⁻¹ :=
    inverse_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂₁ : (21/4:ℝ≥0∞) ∈ Icc (2:ℝ≥0∞) 6 := by
    constructor
    · rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
      norm_num
    · refine ENNReal.div_le_of_le_mul ?_
      norm_num
  refine ((((((FamilyBound.union ?_ ?_).union ?_).union ?_).union ?_).union ?_).union ?_)
  · exact (H.time_top.prod hB H.space_T top_two two_top two_ne_zero top_ne).weaken c₂
  · exact (H.time_top.prod hB H.time_d top_two two_top two_ne_zero top_ne).weaken c₂
  · exact (((H.space 6 ⟨by norm_num,le_rfl⟩).prod hB H.time_d_three six_three top_top top_ne
      top_ne).two_top hs).weaken c₂
  · exact ((H.space_accel h₂₁).prod hB H.time_T e top_two top_ne two_ne_zero).weaken c₂
  · exact (((H.time 6 ⟨by norm_num,le_rfl⟩).prod hB H.accel_T six_three top_top top_ne
      top_ne).two_top hs).weaken c₂
  · exact ((H.conn_square.prod hB H.conn_six ((add_comm _ _).trans six_three) top_top top_ne
      top_ne).two_top hs).weaken (three_factors hF hm₁)
  · exact (((H.accel ⊤ le_top).prod hB H.curv top_two top_top top_ne top_ne).two_top hs).weaken c₂

/-- The products of the non-divergence table. -/
theorem source_family :
    FamilyBound P.toFields Recovery.CurlClasses.source 2 (6/5) (F^3*m^2) := by
  have hB := P.metricFamily
  have c₂ := two_factors (m := m) hF
  have c₃ := three_factors hF hm₁
  have e₁ : (6:ℝ≥0∞)⁻¹ + (3/2)⁻¹ = (6/5)⁻¹ :=
    inverse_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e₂ : (21/4:ℝ≥0∞)⁻¹ + (14/9)⁻¹ = (6/5)⁻¹ :=
    inverse_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e₃ : (14/5:ℝ≥0∞)⁻¹ + 6⁻¹ = (21/11)⁻¹ :=
    inverse_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e₄ : (21/11:ℝ≥0∞)⁻¹ + (42/13)⁻¹ = (6/5)⁻¹ :=
    inverse_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂₁ : (21/4:ℝ≥0∞) ∈ Icc (2:ℝ≥0∞) 6 := by
    constructor
    · rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
      norm_num
    · refine ENNReal.div_le_of_le_mul ?_
      norm_num
  have h₁₄ : (14/5:ℝ≥0∞) ∈ Icc (2:ℝ≥0∞) 6 := by
    constructor
    · rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
      norm_num
    · refine ENNReal.div_le_of_le_mul ?_
      norm_num
  refine ((((((FamilyBound.union ?_ ?_).union ?_).union ?_).union ?_).union ?_).union ?_)
  · exact ((H.time_d_three.prod hB (H.space_T.union H.time_d) three_two top_top top_ne
      top_ne).two_top hs).weaken c₂
  · exact ((H.accel_T.prod hB H.space_T three_two top_top top_ne top_ne).two_top hs).weaken c₂
  · exact (((H.space 6 ⟨by norm_num,le_rfl⟩).prod hB H.time_dd e₁ top_top top_ne
      top_ne).two_top hs).weaken c₂
  · exact ((H.space_accel h₂₁).prod hB H.time_Td e₂ top_two top_ne two_ne_zero).weaken c₂
  · exact ((H.conn_square.prod hB (((H.curv.union H.space_T).union H.space_d).union H.time_d)
      three_two top_top top_ne top_ne).two_top hs).weaken c₃
  · exact (((H.space_accel h₁₄).prod hB H.conn_six e₃ top_top top_ne top_ne).prod hB H.time_T e₄
      top_two top_ne two_ne_zero).weaken c₃
  · exact ((H.accel_d.prod hB H.curv three_two top_top top_ne top_ne).two_top hs).weaken c₂

end Framed.CurlFactors

/-! ### Members of the tables -/

/-- A member of a table with constant `K` is bounded by `K²` times the bound of the products. -/
theorem table_bound {P : Framed s} {hP : P.Maximal} {S : Family} {h p : ℝ≥0∞} (hK : 1 ≤ K)
    (H : FamilyBound P.toFields S h p c) (hh : 1 ≤ h) (hp : 1 ≤ p) (hc : 0 ≤ c)
    {G : ChartPoint → ℝ} (hG : CurlClasses.Table (Framed.setting hP) S K (G ∘ incl)) :
    MixedBound P.toFields h p G (K^2*c) := by
  obtain ⟨q,b,u,hq,hb,hu,he⟩ := hG
  choose i hi using hu
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have h₁ : ∀ y ∈ slab s, G y = ∑ a, b a * P.value S (i a) y := fun y hy => by
    have h₂ := congrFun he (⟨⟨y.1,hy.1⟩,y.2⟩ : P.times × Angular.Space)
    refine h₂.trans ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,← hi a,P.setting_value hP]
    rfl
  have hv (a : Fin q) : MixedBound P.toFields h p (fun y => b a * P.value S (i a) y) (K*c) :=
    (H (i a)).coefficient P.metricFamily (zero_lt_one.trans_le hh).ne' continuousOn_const hK₀
      fun _ _ => hb a
  refine ⟨(continuousOn_finsetSum _ fun a _ => (hv a).cont).congr h₁,by positivity,?_⟩
  refine (P.metricFamily.mixed_sum (Q := fun a (_ : Unit) y => b a * P.value S (i a) y)
    (fun a => .of_continuous fun _ => (hv a).cont) (fun y hy => ?_) hp hh).trans ?_
  · rw [Fields.len_unit,h₁ y hy]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
    rw [Fields.len_unit]
  · refine (Finset.sum_le_sum fun a _ => (hv a).le).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg q),show K^2*c = K*(K*c) by ring]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hq).trans (Nat.floor_le hK₀)) (by positivity))

/-- **Lemma** `st:fd171-2:tables`. The tables are those of the connection setting which the metric
and the frame of the product define on `[0,S] × ℝ³`. Their members are smooth. -/
theorem curl_tables (hΛ : 1 ≤ Λ) (hL : 1 ≤ L) (hK : 1 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S m : ℝ} (D : LowForcingData Λ L S m) {G₁ G₂ : ChartPoint → ℝ},
      CurlClasses.Table D.setting Recovery.CurlClasses.divergence K (G₁ ∘ incl) →
      CurlClasses.Table D.setting Recovery.CurlClasses.source K (G₂ ∘ incl) →
      D.mixed 2 2 (fun _ : Unit => G₁) + D.mixed 2 (6/5) (fun _ : Unit => G₂) ≤
        ENNReal.ofReal (C*m^2) := by
  have h₁ : 1 ≤ sobolevFactor Λ := one_le_sobolev hΛ
  set F : ℝ := 2*L + sobolevFactor Λ with hFd
  have hF : 1 ≤ F := by linarith
  have hF₀ : 0 ≤ F := zero_le_one.trans hF
  refine ⟨2*(K^2*F^3),?_,fun {S m} D {G₁ G₂} hG₁ hG₂ => ?_⟩
  · have h : 1 ≤ K^2*F^3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) (one_le_pow₀ hF)
    linarith
  · have H : D.toFramed.CurlFactors (F*m) := D.curl_factors
    have hc : 0 ≤ F^3*m^2 := by positivity
    have h₂ := (table_bound hK (H.divergence_family D.time hF D.small) one_le_two
      one_le_two hc hG₁).le
    have h₃ := (table_bound hK (H.source_family D.time hF D.small) one_le_two
      (by rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]; norm_num)
      hc hG₂).le
    refine (add_le_add h₂ h₃).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf

end Curvature.Optical.Lapse
