import Curvature.ProductSlab.Sources.Correction
import Curvature.ProductSlab.Sources.FamilyBounds

/-!
# Mixed norms of the signed source polynomials

Lemma `st:fm158-1:source-products`. Put `K = 2B+1`. Every factor of the two families is bounded by
the length of an array of the product, and the square of the connection is counted as one factor of
cost `K²m²`. The rows of the family of the scalar sources have the reciprocal sum `41/42`, those of
the family of the fluxes the sum `9/14`. The lists are the ones of `st:x3-158:signed-sources`, and
the norm of one function is the norm of the array with a single entry.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (Family SourceIndex source_dominated sourceConstant)
open Connection.Family (F₁ F₂)
open Framed (len len_nonneg)

variable {s : ℝ}

/-- The hypotheses of `st:fm158-1:source-products` for the sizes `m` and `M`. -/
structure Framed.SourceInputs (P : Framed s) (B m M : ℝ) : Prop where
  lapse : ∀ z ∈ slab s, 1/2 ≤ P.n z ∧ P.n z ≤ 1
  X_two : P.mixed ⊤ 2 P.X ≤ ENNReal.ofReal (B*m)
  X_three : P.mixed ⊤ 3 P.X ≤ ENNReal.ofReal (B*m)
  AA_four : P.mixed ⊤ 4 P.AA ≤ ENNReal.ofReal (B*m)
  AA_six : P.mixed ⊤ 6 P.AA ≤ ENNReal.ofReal (B*m)
  AA_seven : P.mixed 2 7 P.AA ≤ ENNReal.ofReal (2*B*(M*m))
  rate : P.mixed 2 pE P.Y + P.mixed 2 sE (P.d P.Y) ≤ ENNReal.ofReal m
  D_two : P.mixed ⊤ 2 P.D ≤ ENNReal.ofReal (B*m)
  d_temporal : P.mixed ⊤ 3 (P.d P.pairs₀) ≤ ENNReal.ofReal (B*m)
  lapse_rate : P.mixed ⊤ 2 P.b + P.mixed ⊤ 3 P.b ≤ ENNReal.ofReal (B*m)

/-- The parts of the array `D = (F,dA,TA,dA₀)`. -/
theorem Fields.D_parts (B : Fields s) (z : ChartPoint) : len B.F z ≤ len B.D z ∧
    len (B.d B.pairs) z ≤ len B.D z ∧ len (B.dt B.pairs) z ≤ len B.D z ∧
      len (B.d B.pairs₀) z ≤ len B.D z := by
  obtain ⟨h₁,h₂⟩ := len_elim_le B.F
    (Sum.elim (B.d B.pairs) (Sum.elim (B.dt B.pairs) (B.d B.pairs₀))) z
  obtain ⟨h₃,h₄⟩ := len_elim_le (B.d B.pairs) (Sum.elim (B.dt B.pairs) (B.d B.pairs₀)) z
  obtain ⟨h₅,h₆⟩ := len_elim_le (B.dt B.pairs) (B.d B.pairs₀) z
  exact ⟨h₁,h₃.trans h₂,(h₅.trans h₄).trans h₂,(h₆.trans h₄).trans h₂⟩

/-- The bounds of all factors which occur in the two families, with the cost `x` for one factor and
`y` for the factor in `L²(dt;L⁷)`. -/
structure Framed.FactorBounds (P : Framed s) (x y : ℝ) : Prop where
  X_two : FamilyBound P.toFields (.space + .accel) ⊤ 2 x
  X_three : FamilyBound P.toFields (.space + .accel) ⊤ 3 x
  X_seven : FamilyBound P.toFields (.space + .accel) 2 7 y
  time_seven : FamilyBound P.toFields .time 2 7 y
  conn_four : FamilyBound P.toFields Family.conn ⊤ 4 x
  conn_six : FamilyBound P.toFields Family.conn ⊤ 6 x
  conn_seven : FamilyBound P.toFields Family.conn 2 7 y
  curv : FamilyBound P.toFields .curv ⊤ 2 x
  space_T : FamilyBound P.toFields (.T .space) ⊤ 2 x
  space_d : FamilyBound P.toFields (.d .space) ⊤ 2 x
  time_d : FamilyBound P.toFields (.d .time) ⊤ 2 x
  time_d_z : FamilyBound P.toFields (.d .time) ⊤ zE x
  lapse_z : FamilyBound P.toFields .lapse ⊤ zE x
  time_T : FamilyBound P.toFields (.T .time) 2 pE x
  time_Td : FamilyBound P.toFields (.d (.T .time)) 2 sE x

/-- The hypotheses bound every factor. -/
theorem Framed.SourceInputs.factors {P : Framed s} {B m M : ℝ} (H : P.SourceInputs B m M)
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hm : 0 ≤ m) :
    P.FactorBounds ((2*B+1)*m) ((2*B+1)*(M*m)) := by
  have hF := P.metricFamily
  have hMm : 0 ≤ M*m := mul_nonneg (zero_le_one.trans hM) hm
  have hx : 0 ≤ (2*B+1)*m := mul_nonneg (by linarith) hm
  have hy : 0 ≤ (2*B+1)*(M*m) := mul_nonneg (by linarith) hMm
  have up {a b : ℝ} (hab : a ≤ b) : ENNReal.ofReal a ≤ ENNReal.ofReal b :=
    ENNReal.ofReal_le_ofReal hab
  have h₁ : ENNReal.ofReal (B*m) ≤ ENNReal.ofReal ((2*B+1)*m) :=
    up (mul_le_mul_of_nonneg_right (by linarith) hm)
  have h₂ : ENNReal.ofReal (2*B*(M*m)) ≤ ENNReal.ofReal ((2*B+1)*(M*m)) :=
    up (mul_le_mul_of_nonneg_right (by linarith) hMm)
  have h₃ : ENNReal.ofReal m ≤ ENNReal.ofReal ((2*B+1)*m) :=
    up (le_mul_of_one_le_left hm (by linarith))
  have hc (S : Family) (i : S.Index) : ContinuousOn (P.value S i) (slab s) :=
    (P.value_smooth S i).continuousOn
  -- every value is bounded by the length of an array with a bounded norm
  have of {ι : Type} [Fintype ι] {U : ι → ChartPoint → ℝ} {S : Family} {h z : ℝ≥0∞} {c : ℝ}
      (hc₀ : 0 ≤ c) (hU : P.mixed h z U ≤ ENNReal.ofReal c)
      (hle : ∀ y ∈ slab s, ∀ i : S.Index, |P.value S i y| ≤ len U y) :
      FamilyBound P.toFields S h z c := fun i =>
    .of_len (hc S i) hc₀ hU fun y hy => hle y hy i
  have hX : ∀ y ∈ slab s, ∀ i : (Family.space + Family.accel).Index,
      |P.value (.space + .accel) i y| ≤ len P.X y := by
    rintro y hy (i | i)
    · exact ((P.value_bounds hy).1 i).trans (len_elim_le P.pairs P.a y).1
    · exact (Fields.entry_le_len P.a i y).trans (len_elim_le P.pairs P.a y).2
  have hA : ∀ y ∈ slab s, ∀ i : Family.conn.Index, |P.value Family.conn i y| ≤ len P.AA y := by
    rintro y hy (i | i)
    · exact ((P.value_bounds hy).1 i).trans (len_elim_le P.pairs P.pairs₀ y).1
    · exact ((P.value_bounds hy).2.1 i).trans (len_elim_le P.pairs P.pairs₀ y).2
  have cb (i) : ContinuousOn (P.b i) (slab s) := (P.b_smooth i).continuousOn
  have cd (i) : ContinuousOn (P.d P.pairs₀ i) (slab s) :=
    (P.d_smooth P.pairs₀_smooth i).continuousOn
  have d₂ : P.mixed ⊤ 2 (P.d P.pairs₀) ≤ ENNReal.ofReal (B*m) :=
    (Fields.mixed_mono fun y _ => (P.D_parts y).2.2.2).trans H.D_two
  have dz : P.mixed ⊤ zE (P.d P.pairs₀) ≤ ENNReal.ofReal (B*m) :=
    hF.mixed_between cd one_le_two zE_mem.1 zE_mem.2 d₂ H.d_temporal
  have bz : P.mixed ⊤ zE P.b ≤ ENNReal.ofReal (B*m) :=
    hF.mixed_between cb one_le_two zE_mem.1 zE_mem.2 (le_self_add.trans H.lapse_rate)
      (le_add_self.trans H.lapse_rate)
  exact {
    X_two := of hx (H.X_two.trans h₁) hX
    X_three := of hx (H.X_three.trans h₁) hX
    X_seven := of hy (H.AA_seven.trans h₂) fun y hy' i => (hX y hy' i).trans (P.X_le hy')
    time_seven := of hy (H.AA_seven.trans h₂) fun y hy' i =>
      ((P.value_bounds hy').2.1 i).trans (len_elim_le P.pairs P.pairs₀ y).2
    conn_four := of hx (H.AA_four.trans h₁) hA
    conn_six := of hx (H.AA_six.trans h₁) hA
    conn_seven := of hy (H.AA_seven.trans h₂) hA
    curv := of hx (H.D_two.trans h₁) fun y _ i =>
      (Fields.entry_le_len P.F i y).trans (P.D_parts y).1
    space_T := of hx (H.D_two.trans h₁) fun y hy i =>
      ((P.value_bounds hy).2.2.1 i).trans (P.D_parts y).2.2.1
    space_d := of hx (H.D_two.trans h₁) fun y hy i =>
      ((P.value_bounds hy).2.2.2.1 i).trans (P.D_parts y).2.1
    time_d := of hx (d₂.trans h₁) fun y hy i => (P.value_bounds hy).2.2.2.2.2.1 i
    time_d_z := of hx (dz.trans h₁) fun y hy i => (P.value_bounds hy).2.2.2.2.2.1 i
    lapse_z := of hx (bz.trans h₁) fun y _ i => Fields.entry_le_len P.b i y
    time_T := of hx ((le_self_add.trans H.rate).trans h₃) fun y hy i =>
      (P.value_bounds hy).2.2.2.2.1 i
    time_Td := of hx ((le_add_self.trans H.rate).trans h₃) fun y hy i =>
      (P.value_bounds hy).2.2.2.2.2.2 i }

section Exponents

private theorem four_four : (4:ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := holder_four_four

private theorem six_six : (6:ℝ≥0∞)⁻¹ + 6⁻¹ = 3⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp)]
  norm_num

private theorem top_top : (⊤:ℝ≥0∞)⁻¹ + ⊤⁻¹ = ⊤⁻¹ := by simp
private theorem top_two : (⊤:ℝ≥0∞)⁻¹ + 2⁻¹ = 2⁻¹ := by simp
private theorem two_top' : (2:ℝ≥0∞)⁻¹ + ⊤⁻¹ = 2⁻¹ := by simp

end Exponents

namespace Framed.FactorBounds

variable {P : Framed s} {K m M : ℝ} (H : P.FactorBounds (K*m) (K*(M*m)))
include H

/-- The square of the connection as one factor, in the second and the third norm. -/
theorem square {z : ℝ≥0∞} (hz : z ∈ Icc (2:ℝ≥0∞) 3) :
    FamilyBound P.toFields (Family.conn * Family.conn) ⊤ z (K*m*(K*m)) := by
  have h₂ := H.conn_four.prod P.metricFamily H.conn_four four_four top_top ENNReal.top_ne_zero
    ENNReal.top_ne_zero
  have h₃ := H.conn_six.prod P.metricFamily H.conn_six six_six top_top ENNReal.top_ne_zero
    ENNReal.top_ne_zero
  exact fun i => ⟨(h₂ i).cont,(h₂ i).nonneg,P.metricFamily.mixed_between (fun _ => (h₂ i).cont)
    one_le_two hz.1 hz.2 (h₂ i).le (h₃ i).le⟩

variable (hs : s ≤ 1) (hK : 1 ≤ K) (hm : 0 ≤ m) (hm₁ : m ≤ 1)
include hs hK hm hm₁

/-- The values of the family of the scalar sources. -/
theorem scalar_family : FamilyBound P.toFields F₁ 2 rE (K^4*m^2) := by
  have hF := P.metricFamily
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hK₂ : K ≤ K^2 := le_self_pow₀ hK two_ne_zero
  have c₁ : K*m ≤ K^2*m := mul_le_mul_of_nonneg_right hK₂ hm
  have c₂ : K*m*(K*m) ≤ K^2*m := by
    have h : K*m*(K*m) = K^2*m*m := by ring
    rw [h]
    exact mul_le_of_le_one_right (by positivity) hm₁
  have hc : K^2*m*(K^2*m) = K^4*m^2 := by ring
  rw [← hc]
  have hz : (zE:ℝ≥0∞)⁻¹ + 2⁻¹ = rE⁻¹ := (add_comm _ _).trans holder_two_z
  refine FamilyBound.union (FamilyBound.union ?_ ?_) ?_
  · exact ((H.time_d_z.weaken c₁).prod hF ((H.curv.union H.space_T).weaken c₁) hz top_top
      ENNReal.top_ne_zero ENNReal.top_ne_zero).two_top hs
  · rintro ⟨i,j | j⟩
    · exact ((H.X_three i).weaken c₁).mul hF ((H.time_Td j).weaken c₁) holder_three_s top_two
        ENNReal.top_ne_zero two_ne_zero
    · exact ((H.X_two i).weaken c₁).mul hF (((H.conn_six.prod hF H.time_T holder_six_p top_two
        ENNReal.top_ne_zero two_ne_zero) j).weaken c₂) holder_two_z top_two ENNReal.top_ne_zero
          two_ne_zero
  · exact (((H.lapse_z.weaken c₁).union ((H.square zE_mem).weaken c₂)).prod hF
      ((((H.curv.weaken c₁).union ((H.space_T.union H.space_d).weaken c₁)).union
        (H.time_d.weaken c₁)).union ((H.square ⟨le_rfl,by norm_num⟩).weaken c₂)) hz top_top
          ENNReal.top_ne_zero ENNReal.top_ne_zero).two_top hs

omit hs hm in
/-- The values of the family of the fluxes. -/
theorem flux_family (hM : 1 ≤ M) : FamilyBound P.toFields F₂ 2 sE (K^4*(M*m^2)) := by
  have hF := P.metricFamily
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hm₂ : 0 ≤ m^2 := sq_nonneg m
  have c₀ : m^2 ≤ M*m^2 := le_mul_of_one_le_left hm₂ hM
  have c₁ : K*m*(K*m) ≤ K^4*(M*m^2) := by
    calc K*m*(K*m) = K^2*m^2 := by ring
      _ ≤ K^4*(M*m^2) := mul_le_mul (pow_le_pow_right₀ hK (by norm_num)) c₀ hm₂ (by positivity)
  have c₂ : K*(M*m)*(K*m) ≤ K^4*(M*m^2) := by
    calc K*(M*m)*(K*m) = K^2*(M*m^2) := by ring
      _ ≤ K^4*(M*m^2) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num))
        (mul_nonneg hM₀ hm₂)
  have c₃ : K*m*(K*m)*(K*(M*m)) ≤ K^4*(M*m^2) := by
    calc K*m*(K*m)*(K*(M*m)) = K^3*(M*m^2)*m := by ring
      _ ≤ K^3*(M*m^2) := mul_le_of_le_one_right (by positivity) hm₁
      _ ≤ K^4*(M*m^2) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num))
        (mul_nonneg hM₀ hm₂)
  have hz : (7:ℝ≥0∞)⁻¹ + 2⁻¹ = sE⁻¹ := (add_comm _ _).trans holder_two_seven
  have hD {S S' : Family} (h : FamilyBound P.toFields S 2 7 (K*(M*m)))
      (h' : FamilyBound P.toFields S' ⊤ 2 (K*m)) :
      FamilyBound P.toFields (S * S') 2 sE (K^4*(M*m^2)) :=
    (h.prod hF h' hz two_top' two_ne_zero ENNReal.top_ne_zero).weaken c₂
  refine FamilyBound.union (FamilyBound.union ?_ (hD H.time_seven (H.space_T.union H.curv))) ?_
  · rintro ⟨i,j | (j | j) | j⟩
    · exact hD H.X_seven H.curv (i,j)
    · exact hD H.X_seven H.space_T (i,j)
    · exact ((H.X_three.prod hF H.time_T holder_three_p top_two ENNReal.top_ne_zero
        two_ne_zero) (i,j)).weaken c₁
    · exact hD H.X_seven (H.space_d.union_d H.time_d) (i,j)
  · exact ((H.square ⟨le_rfl,by norm_num⟩).prod hF H.conn_seven holder_two_seven top_two
      ENNReal.top_ne_zero two_ne_zero).weaken c₃

end Framed.FactorBounds

/-- **Lemma** `st:fm158-1:source-products`, with the constant `12 C_src (2B+1)⁴`. -/
theorem source_products {B m M : ℝ} (hB : 1 ≤ B) (hM : 1 ≤ M) (hm : 0 ≤ m) (hm₁ : m ≤ 1)
    (P : LocalProduct s) (H : P.SourceInputs B m M) (i : SourceIndex) :
    P.mixed 2 rE (fun _ : Unit => P.source i) ≤
        ENNReal.ofReal (12 * sourceConstant.{0,0,0} * (2*B+1)^4 * m^2) ∧
      ∑ l, P.mixed 2 sE (fun _ : Unit => P.flux i l) ≤
        ENNReal.ofReal (12 * sourceConstant.{0,0,0} * (2*B+1)^4 * (M*m^2)) := by
  have hF := H.factors hB hM hm
  have hK : 1 ≤ 2*B+1 := by linarith
  have hn : ContinuousOn P.n (slab s) := P.lapse_smooth.continuousOn
  have hn₁ : ∀ y ∈ slab s, P.n y ∈ Icc (1/2:ℝ) (3/2) := fun y hy =>
    ⟨(H.lapse y hy).1,(H.lapse y hy).2.trans (by norm_num)⟩
  have h₀ := source_dominated.{0,0,0}
  have hC : 0 ≤ sourceConstant.{0,0,0} := zero_le_one.trans h₀.one_le
  have a₁ : 0 ≤ (2*B+1)^4*m^2 := by positivity
  have a₂ : 0 ≤ (2*B+1)^4*(M*m^2) :=
    mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans hM) (sq_nonneg m))
  constructor
  · refine ((hF.scalar_family P.time hK hm hm₁).evalList P.metricFamily a₁ one_le_rE one_le_two hn
      hn₁ _).le.trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_right (h₀.low i) a₁).trans ?_
    have := mul_nonneg hC a₁
    linarith
  · have h₁ (l : Fin 3) : P.mixed 2 sE (fun _ : Unit => P.flux i l) ≤
        ENNReal.ofReal (sourceConstant.{0,0,0} * ((2*B+1)^4*(M*m^2))) :=
      ((hF.flux_family hK hm₁ hM).evalList P.metricFamily a₂ one_le_sE one_le_two hn
        hn₁ _).le.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (h₀.flux i l) a₂))
    refine (Finset.sum_le_sum fun l _ => h₁ l).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      ← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_mul zero_le_three]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_nonneg hC a₂
    linarith

end Curvature.Optical.Lapse
